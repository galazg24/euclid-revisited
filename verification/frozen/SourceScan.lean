/-
  SourceScan.lean — the **authoritative** trusted-path scan, by environment walk.

  This is the environment-walk companion to `tools/lean/DumpEnv.lean` demanded by
  `method/RULES/R2-assumption-discipline.md` R2.8 and by `method/TOOLING/TOOLING-SPEC.md`
  § "The §4.9 residual item".  It decides

      zero `sorry` · zero project `axiom` · zero `unsafe` · zero `partial`

  from the **compiled Lean environment**, never from source text.  The historical reason
  is measured, not hypothetical: a source-level grep over Book I's own tree reports
  4 `axiom` lines and 71 `sorry` lines, every one of them prose inside a doc comment
  (`audit/book-i-v7r-final-closure/FINAL_INDEPENDENT_REVIEW.md` §9).  The environment
  says 0 and 0.  A grep may advise; it may never decide.

  ## What it computes

  * **§A per-canonical closure** — `Lean.collectAxioms` for every canonical root named in
    the manifest (the same mechanism `tools/v7/r6_trust_boundary.sh` uses for C9), flagging
    `sorryAx`, any axiom outside the sanctioned set, and any axiom declared by the project
    itself.
  * **§B whole-scope axiom union** — one shared traversal seeded with *every* declaration in
    scope (not merely the canonicals; the independent reviewer's stronger method — 1879
    declarations rather than 48).  Type **and** value are traversed, with
    `ConstantInfo.value? (allowOpaque := true)`: `value?` returns `none` for theorems on
    Lean 4.31 unless projected constructor-wise, which is exactly the silent
    under-reporting `V7-A5-001` fell into.  If the union is not a subset of the sanctioned
    set, a second, per-declaration pass attributes each offending axiom to the declarations
    that reach it.
  * **§C declaration-kind enumeration** — every `axiom`, `unsafe`, `partial` and `opaque`
    entry in scope, split into user-written and compiler-generated (`_unsafe_rec`
    companions and other internal details), read off `ConstantInfo` at load time rather
    than guessed from syntax.

  Any failure in §A, §B or §C throws, so the process exit code is non-zero.

  ## §0 — the book partition, and why "scope" is not "filter"

  `elements/` is ONE Lake package that every book adds files to (`method/RULES/R1`), so the
  compiled environment holds every book at once.  From gate G2 of Book II that environment
  contains fourteen deliberately `sorry`-bodied canonicals, and an unpartitioned walk
  therefore reports Book I — frozen, accepted — as FAIL.  The gate question is per-book, so
  §0 decides which book each in-scope MODULE belongs to.

  The danger in any such scoping is that it quietly narrows what is checked and a real
  `sorry` hides in the gap between books.  §0 is built against that:

  * attribution **partitions**: every in-scope module is attributed to exactly one book, or
    lands in an explicitly named **unattributed** bucket;
  * unattributed modules are scanned by **every** book's run — the safe direction, never
    dropped;
  * a run of book *B* scans *B*'s modules ∪ every **earlier** book's ∪ every unattributed
    module, and skips exactly the modules of strictly **later** books, which it names
    together with the run that does cover them.  The union over all books is the whole
    package;
  * a module attributed to a later book that is nevertheless in an earlier book's own
    import closure is a hard error, not a silent exclusion: that is the only shape in which
    the partition could hide a dependency.

  A book whose findings are zero is therefore distinguishable from a book that was not
  examined: the former prints `PASS` over a stated scanned-module count, the latter does
  not appear at all except in the "did NOT check" footer.

  ### §0's ledger, and who else may read it

  §0's attribution is also the ONLY attribution in this repository.  The advisory grep
  sweep in `tools/v7/source_scan.sh` needs the same per-book scope — an unpartitioned
  package-wide grep beside a partitioned walk invites the reader to attribute a later
  book's hits to this one — and a second, source-text attribution rule that could disagree
  with this one would be a worse defect than the mis-scoped figure it fixed.  So §0
  publishes what it computed: with `SOURCE_SCAN_PARTITION_LEDGER=<path>` it writes one TSV
  row per in-scope module,

      <module>\t<book | "-" when unattributed>\t<scanned | skipped>

  and with `SOURCE_SCAN_PARTITION_ONLY=1` it stops there, having decided nothing.  The
  arrow points ONE WAY: the ledger scopes the advisory grep; nothing this file computes has
  ever read, or may ever read, the grep's output.  A §0 consistency finding under
  `SOURCE_SCAN_PARTITION_ONLY=1` still throws, so a consumer of the ledger cannot silently
  receive an attribution §0 itself rejected.

  ## Running it

  It imports only `Lean` statically and loads the libraries under test with
  `Lean.importModules`, so the *same* file runs under all four packages:

      (cd elements       && SOURCE_SCAN_IMPORTS=Elements        lake env lean ../tools/v7/SourceScan.lean)
      (cd lean           && SOURCE_SCAN_IMPORTS=Euclid          lake env lean ../tools/v7/SourceScan.lean)
      (cd elements-model && SOURCE_SCAN_IMPORTS=ElementsModel   lake env lean ../tools/v7/SourceScan.lean)
      (cd model          && SOURCE_SCAN_IMPORTS=EuclidModel     lake env lean ../tools/v7/SourceScan.lean)

  or, in practice, via `tools/v7/source_scan.sh`, which does all of that and adds the
  clearly-labelled advisory grep.

  `DumpEnv.lean`'s standing caveat — *"the dump is taken inside `run_cmd` … not from a bare
  `importModules`, whose extension state is not guaranteed to be loaded"* — is about
  **environment extensions** (the class and instance registries, declaration ranges).  This
  file reads none of them.  Everything it needs — the constant table, `ConstantInfo.value?`,
  and `DefinitionSafety` — is core environment state that `importModules` populates
  completely, and `Lean.collectAxioms` is run under `Lean.withEnv` on that environment.
  Instance inhabitation, which *does* need the extensions, lives in
  `tools/v7/Book_ModelTrustCheck.lean`, which imports its library statically.

  ## Configuration (all optional; every default is Book I's)

  | variable | meaning | default |
  |---|---|---|
  | `SOURCE_SCAN_IMPORTS`    | comma-separated modules to import                          | `Elements` |
  | `SOURCE_SCAN_ROOTS`      | comma-separated namespace roots that count as "the project"| the roots of `SOURCE_SCAN_IMPORTS` |
  | `SOURCE_SCAN_MANIFEST`   | manifest supplying canonical roots; empty string skips §A  | `../docs/v7-manifest/MANIFEST.tsv` |
  | `SOURCE_SCAN_SANCTIONED` | comma-separated sanctioned axiom closure                    | `propext,Classical.choice,Quot.sound` |
  | `SOURCE_SCAN_LABEL`      | label printed in the header (a book id, a package name)     | `(unlabelled)` |
  | `SOURCE_SCAN_UNION`      | `0` disables §B (only for a package whose union walk is not affordable) | `1` |
  | `SOURCE_SCAN_MAX_REPORT` | how many offending declarations to name per finding         | `25` |
  | `SOURCE_SCAN_PARTITION`  | `1` enables the §0 book partition; `0` walks the whole package | `0` |
  | `SOURCE_SCAN_BOOK`       | the book this run is about, a roman numeral                 | `` |
  | `SOURCE_SCAN_BOOK_ORDER` | every book, in production order, comma-separated            | `` |
  | `SOURCE_SCAN_BOOK_NAMESPACES` | `;`-separated `<roman>=<module-prefix>,...` declarations | `` |
  | `SOURCE_SCAN_PARTITION_LEDGER` | write §0's module→book attribution to this path as TSV | `` (not written) |
  | `SOURCE_SCAN_PARTITION_ONLY` | `1` stops after §0 (ledger only); §A/§B/§C do not run and nothing is decided | `0` |

  With `SOURCE_SCAN_PARTITION=0` the behaviour is exactly what it was before the partition
  existed: the whole package is walked.  That is what the model packages and the Track 1
  packages get, because no manifest attributes their declarations to a book.

  Proves nothing and modifies nothing.
-/
import Lean

open Lean

namespace SourceScan

/-! ## Configuration helpers -/

/-- Whitespace strip.  `String.trim` is deprecated on this toolchain in favour of
`String.trimAscii`, which returns a `String.Slice`. -/
def strip (s : String) : String := s.trimAscii.toString

def splitCommas (s : String) : List String :=
  (s.splitOn ",").map strip |>.filter (· != "")

def strToName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n p => Name.mkStr n p) Name.anonymous

def getEnvStr (key : String) (dflt : String) : IO String := do
  pure ((← IO.getEnv key).getD dflt)

/-! ## Scope -/

/-- Is this module part of the development under test?  Root-namespace based, exactly like
`DumpEnv.lean`'s `isElementsModule`, but with the root set supplied by configuration so the
same file serves `Elements`, `Euclid`, `ElementsModel`, `EuclidModel` and any later book's
library. -/
def inScope (roots : List Name) (m : Name) : Bool :=
  roots.contains m.getRoot

/-! ## §0 Book partition -/

/-- Transitive import closure of `seeds`, restricted to in-scope modules.  Read off
`ModuleData.imports` — the environment's own record of what was imported — not from the
`import` lines of the source text. -/
def importClosure (modData : Array ModuleData) (idx : Std.HashMap Name Nat)
    (roots : List Name) (seeds : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := seeds
  while h : stack.size > 0 do
    let m := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains m then continue
    if !inScope roots m then continue
    seen := seen.insert m
    match idx[m]? with
    | none => pure ()
    | some i => for im in modData[i]!.imports do stack := stack.push im.module
  return seen

/-- `"I=;II=Elements.BookII"` → `[("I", []), ("II", [`Elements.BookII])]`.

A book that keeps its files in its own directory (Book II onward, R1.1–R1.3) declares the
namespace they live in.  Book I predates that convention and declares none: every Book I
module is attributed by import closure, or falls unattributed and is scanned anyway. -/
def parseBookNamespaces (s : String) : List (String × List Name) :=
  (s.splitOn ";").filterMap fun item =>
    let item := strip item
    if item == "" then none
    else match item.splitOn "=" with
      | [b, ns] => some (strip b, (splitCommas ns).map strToName)
      | [b]     => some (strip b, [])
      | _       => none

/-- Books whose DECLARED namespace claims `m`.  More than one is a configuration error, not
a tie to be broken silently. -/
def declaredClaimants (nss : List (String × List Name)) (m : Name) : List String :=
  (nss.filter (fun (_, ps) => ps.any (fun p => p.isPrefixOf m))).map (·.1)

/-- Which book `m` belongs to, or `none` for the unattributed bucket.

Declared namespace first; then the EARLIEST book in `order` whose canonical import closure
reaches `m`.  "Earliest" is what puts a shared foundation module (`Elements.Axioms`,
`Elements.Basic`) in Book I and thereby makes an earlier book's scanned set a subset of a
later book's, rather than two overlapping filters. -/
def attributeModule (order : List String) (nss : List (String × List Name))
    (closures : List (String × NameSet)) (m : Name) : Option String :=
  match declaredClaimants nss m with
  | b :: _ => some b
  | [] =>
    order.find? fun b =>
      match closures.lookup b with
      | some c => c.contains m
      | none   => false

/-- Position of a book in the production order; `none` for a book the order does not name. -/
def bookRank (order : List String) (b : String) : Option Nat := order.findIdx? (· == b)

/-- The book a canonical's proposition id belongs to: `"II.13"` → `"II"`. -/
def bookOfProp (prop : String) : String :=
  match (prop.splitOn ".") with
  | b :: _ => strip b
  | []     => ""

/-! ## Dependency traversal

Mirrors `tools/v7/R6_TrustAndBoundary.lean`'s `constantsIn`/`directConstants`, which in turn
mirror what `Lean.collectAxioms` does internally.  Kept here rather than reused so this file
imports only `Lean` and can therefore run under a package that does not build `Elements`. -/

partial def constantsIn (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => constantsIn a (constantsIn f acc)
  | .lam _ t b _ | .forallE _ t b _ => constantsIn b (constantsIn t acc)
  | .letE _ t v b _ => constantsIn b (constantsIn v (constantsIn t acc))
  | .mdata _ b | .proj _ _ b => constantsIn b acc
  | _ => acc

/-- Direct constant dependencies of a declaration: its type, plus its value.

`ConstantInfo.value?` is called with `allowOpaque := true`; on Lean 4.31 the default
returns `none` for theorems, which silently drops every proof-level dependency. -/
def directConstants (ci : ConstantInfo) : NameSet :=
  let fromType := constantsIn ci.type
  match ci.value? (allowOpaque := true) with
  | some v => constantsIn v fromType
  | none   => fromType

/-- One shared traversal from many seeds.  Returns the set of `axiom` constants reachable
from `seeds`, together with the number of constants visited.  Uses an explicit stack rather
than recursion so a Mathlib-sized closure does not overflow. -/
def reachableAxioms (env : Environment) (seeds : Array Name) : NameSet × Nat := Id.run do
  let mut seen : NameSet := {}
  let mut axs  : NameSet := {}
  let mut stack : Array Name := seeds
  let mut visited := 0
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    visited := visited + 1
    match env.find? n with
    | none => continue
    | some ci =>
      if ci matches .axiomInfo _ then
        axs := axs.insert n
      for d in (directConstants ci) do
        unless seen.contains d do stack := stack.push d
  return (axs, visited)

/-! ## Manifest -/

structure Canonical where
  prop : String
  decl : Name
  deriving Inhabited

/-- The book a canonical belongs to, from its proposition id (`"II.13"` → `"II"`).  The
proposition id IS the book attribution for a canonical: nothing is inferred. -/
def Canonical.book (c : Canonical) : String := bookOfProp c.prop

/-- Canonical roots are read from the manifest **at elaboration time**, never transcribed —
the `R5.8` discipline `tools/v7/R6_OrderAudit.lean` established and every later checker is
required to adopt. -/
def parseManifest (content : String) : Except String (List Canonical) := do
  let mut rows : List Canonical := []
  for line in content.splitOn "\n" do
    match line.splitOn "\t" with
    | "canonical" :: prop :: nm :: _ => rows := rows ++ [{ prop := prop, decl := strToName nm }]
    | _ => pure ()
  if rows.isEmpty then throw "manifest contained no `canonical` rows"
  return rows

/-! ## Reporting -/

def bullet (l : List String) (maxReport : Nat) : List String :=
  let shown := l.take maxReport
  let rest  := l.length - shown.length
  shown.map (fun s => s!"      {s}") ++
    (if rest == 0 then [] else [s!"      … and {rest} more"])

end SourceScan

open SourceScan in
run_cmd do
  let importsRaw ← getEnvStr "SOURCE_SCAN_IMPORTS" "Elements"
  let imports    := (splitCommas importsRaw).map strToName
  if imports.isEmpty then throwError "SOURCE_SCAN_IMPORTS is empty; nothing to scan"
  let rootsRaw   ← getEnvStr "SOURCE_SCAN_ROOTS" ""
  let roots      := if strip rootsRaw == "" then imports.map Name.getRoot
                    else (splitCommas rootsRaw).map (fun s => (strToName s).getRoot)
  let manifest   ← getEnvStr "SOURCE_SCAN_MANIFEST" "../docs/v7-manifest/MANIFEST.tsv"
  let sanctioned := ((splitCommas (← getEnvStr "SOURCE_SCAN_SANCTIONED"
                        "propext,Classical.choice,Quot.sound")).map strToName)
  let label      ← getEnvStr "SOURCE_SCAN_LABEL" "(unlabelled)"
  let doUnion    := (← getEnvStr "SOURCE_SCAN_UNION" "1") != "0"
  let maxReport  := ((← getEnvStr "SOURCE_SCAN_MAX_REPORT" "25").toNat?).getD 25
  let doPartition := (← getEnvStr "SOURCE_SCAN_PARTITION" "0") != "0"
  let book       ← getEnvStr "SOURCE_SCAN_BOOK" ""
  let order      := splitCommas (← getEnvStr "SOURCE_SCAN_BOOK_ORDER" "")
  let bookNs     := parseBookNamespaces (← getEnvStr "SOURCE_SCAN_BOOK_NAMESPACES" "")
  let ledgerPath ← getEnvStr "SOURCE_SCAN_PARTITION_LEDGER" ""
  let partitionOnly := (← getEnvStr "SOURCE_SCAN_PARTITION_ONLY" "0") != "0"

  -- The libraries under test, loaded into their own environment.
  let env ← importModules (imports.toArray.map (fun m => { module := m })) {}

  let modNames := env.header.moduleNames
  let modData  := env.header.moduleData

  -- The manifest is read ONCE, up front: §0 needs the canonical→book map to seed the
  -- import closure, and §A needs the same rows.  Two readings could disagree.
  let manifestRows : List Canonical ←
    if strip manifest == "" then pure []
    else do
      unless (← System.FilePath.pathExists manifest) do
        throwError "SOURCE SCAN: manifest not found: {manifest} \
(set SOURCE_SCAN_MANIFEST, or set it to the empty string to skip §A deliberately)"
      match parseManifest (← IO.FS.readFile manifest) with
      | .ok rs   => pure rs
      | .error e => throwError "SOURCE SCAN: {e} ({manifest})"

  -- ======================================================= §0 book partition
  -- Every in-scope module, and the index needed to walk the import graph.
  let mut allScopeMods : Array Name := #[]
  let mut modIdx : Std.HashMap Name Nat := {}
  for _h : i in [0:modNames.size] do
    let m := modNames[i]!
    modIdx := modIdx.insert m i
    if inScope roots m then allScopeMods := allScopeMods.push m

  if doPartition && book == "" then
    throwError "SOURCE SCAN §0: SOURCE_SCAN_PARTITION=1 with no SOURCE_SCAN_BOOK. \
A partitioned run must say which book it is about; refusing to guess."
  if doPartition && (bookRank order book).isNone then
    throwError "SOURCE SCAN §0: book {book} is not in the production order \
[{String.intercalate ", " order}].  A book outside the order has no 'later books' to \
exclude and no earlier books to include; refusing to partition on it."

  -- Mechanism 2's seeds: the MODULE each canonical actually lives in, read from the
  -- environment (`const2ModIdx`), not from a manifest column that could disagree with it.
  let seedModulesOf (b : String) : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for r in manifestRows do
      if r.book == b then
        match env.const2ModIdx[r.decl]? with
        | some mi => acc := acc.push (modNames[mi.toNat]!)
        | none    => pure ()
    return acc
  let seeds   := order.map (fun b => (b, seedModulesOf b))
  let closures := seeds.map (fun (b, sd) => (b, importClosure modData modIdx roots sd))

  let attrOf (m : Name) : Option String := attributeModule order bookNs closures m
  let myRank := (bookRank order book).getD 0
  -- A run of book B covers B, every EARLIER book, and everything unattributed.  Only the
  -- modules of strictly LATER books are skipped.
  let coveredMod (m : Name) : Bool :=
    if !doPartition then true
    else match attrOf m with
      | none   => true
      | some b => match bookRank order b with
                  | some r => r <= myRank
                  | none   => true

  -- Every declaration in the covered scope, with its module.
  let mut scopeMods : Array Name := #[]
  let mut skippedMods : Array (Name × String) := #[]
  let mut decls : Array (Name × Name) := #[]   -- (declaration, module)
  let mut skippedDecls := 0
  for m in allScopeMods do
    let i := modIdx[m]!
    if coveredMod m then
      scopeMods := scopeMods.push m
      for n in modData[i]!.constNames do
        decls := decls.push (n, m)
    else
      skippedMods := skippedMods.push (m, (attrOf m).getD "?")
      skippedDecls := skippedDecls + modData[i]!.constNames.size

  let declNames := decls.map (·.1)
  let userDecls := decls.filter (fun (n, _) => !n.isInternalDetail)

  IO.println "SOURCE SCAN — authoritative trusted-path check (environment walk)"
  IO.println "================================================================"
  IO.println s!"  label                 : {label}"
  IO.println s!"  toolchain             : {Lean.versionString}"
  IO.println s!"  imported modules      : {String.intercalate ", " (imports.map (·.toString))}"
  IO.println s!"  in-scope roots        : {String.intercalate ", " (roots.map (·.toString))}"
  IO.println s!"  in-scope modules      : {scopeMods.size}   (of {modNames.size} loaded)"
  IO.println s!"  in-scope declarations : {decls.size}   ({userDecls.size} non-internal)"
  IO.println s!"  sanctioned axioms     : \{{String.intercalate ", " (sanctioned.map (·.toString))}}"
  IO.println s!"  book partition        : \
{if doPartition then s!"ON — book {book}, production order {String.intercalate ", " order}" else "OFF — the whole package is walked"}"
  IO.println ""

  if decls.isEmpty then
    throwError "SOURCE SCAN: no declarations in scope — roots {roots} match no loaded module. \
This is a configuration error, not a pass."

  let mut errs : List String := []

  -- =========================================================== §0 partition ledger
  IO.println "== §0  Book partition — which modules this run covers, and which it does not =="
  if !doPartition then
    IO.println "  OFF.  Every in-scope module is walked, exactly as before the partition"
    IO.println "  existed.  Nothing below is scoped away."
    IO.println ""
  else
    -- Attribution counts, and the two buckets that must never be silent.
    let mut perBook : List (String × Nat × Nat) := []      -- book, modules, declarations
    for b in order do
      let ms := allScopeMods.filter (fun m => attrOf m == some b)
      let ds := ms.foldl (fun acc m => acc + modData[modIdx[m]!]!.constNames.size) 0
      perBook := perBook ++ [(b, ms.size, ds)]
    let unattributed := allScopeMods.filter (fun m => (attrOf m).isNone)
    let unattributedDecls :=
      unattributed.foldl (fun acc m => acc + modData[modIdx[m]!]!.constNames.size) 0

    if manifestRows.isEmpty then
      IO.println "  NOTE: no manifest, so mechanism 2 (canonical import closure) contributes"
      IO.println "  nothing and attribution rests on declared namespaces alone.  Everything"
      IO.println "  else falls UNATTRIBUTED and is therefore SCANNED — the run over-scans"
      IO.println "  rather than under-scans, but its per-book figures are not comparable to a"
      IO.println "  run that had the manifest."
      IO.println ""
    IO.println "  Attribution, in order.  1 = the book's declared module namespace;"
    IO.println "  2 = the earliest book whose canonicals' import closure reaches the module."
    for (b, nss) in bookNs do
      IO.println s!"    1  book {b} declares : \
{if nss.isEmpty then "(none — attributed by import closure only)" else String.intercalate ", " (nss.map (·.toString))}"
    for (b, sd) in seeds do
      let c := (closures.lookup b).getD {}
      IO.println s!"    2  book {b} closure  : {sd.size} canonical module seed(s) → \
{(allScopeMods.filter (fun m => c.contains m)).size} module(s) reached"
    IO.println ""
    IO.println s!"  in-scope modules (whole package)     : {allScopeMods.size}"
    for (b, nm, nd) in perBook do
      let r := (bookRank order b).getD 0
      let tag := if b == book then "[THIS BOOK — scanned]"
                 else if r < myRank then "[earlier book — scanned]"
                 else "[LATER BOOK — NOT SCANNED HERE]"
      IO.println s!"    attributed to book {b} : {nm} module(s), {nd} declaration(s)  {tag}"
    IO.println s!"    unattributed (no book claims it)   : {unattributed.size} module(s), \
{unattributedDecls} declaration(s)  [SCANNED HERE — the safe direction]"
    for r in bullet (unattributed.toList.map (·.toString)) maxReport do IO.println r
    IO.println "    ------------------------------------------------------------------"
    IO.println s!"    scanned in this run                : {scopeMods.size} module(s), \
{decls.size} declaration(s)"
    IO.println s!"    NOT scanned in this run            : {skippedMods.size} module(s), \
{skippedDecls} declaration(s)"
    for (m, b) in skippedMods do
      IO.println s!"      {m}\t(book {b}; covered by: source_scan.sh --book {b})"
    IO.println ""

    -- The arithmetic is asserted, not assumed: scoping must partition, not leak.
    unless scopeMods.size + skippedMods.size == allScopeMods.size do
      errs := errs ++ [s!"§0: partition arithmetic does not close — \
{scopeMods.size} scanned + {skippedMods.size} skipped ≠ {allScopeMods.size} in scope"]

    -- Nothing may be skipped without a named later book to cover it.
    for (m, b) in skippedMods do
      if (bookRank order b).isNone then
        errs := errs ++ [s!"§0: module {m} was skipped but is attributed to no book in the \
production order; a module may only be skipped when a NAMED later book's run covers it"]

    -- A module claimed by two declared namespaces is a configuration error, not a tie.
    for m in allScopeMods do
      let claimants := declaredClaimants bookNs m
      if claimants.length > 1 then
        errs := errs ++ [s!"§0: module {m} is claimed by {claimants.length} books' declared \
namespaces ({String.intercalate ", " claimants}); attribution must be unique"]

    -- THE hole this design could have: a module attributed to a LATER book that an EARLIER
    -- book's own canonicals import.  Excluding it would drop a dependency of the earlier
    -- book from that book's scan.  It is an error, never a silent exclusion.
    for (b, c) in closures do
      let br := (bookRank order b).getD 0
      for m in allScopeMods do
        if c.contains m then
          match attrOf m with
          | some ob =>
            if ((bookRank order ob).getD 0) > br then
              errs := errs ++ [s!"§0: module {m} is attributed to book {ob} but lies in book \
{b}'s own canonical import closure; the partition would hide a dependency of book {b}"]
          | none => pure ()

    -- Manifest rows for a book the order does not name would otherwise fall through §A.
    let strayRows := manifestRows.filter (fun r => (bookRank order r.book).isNone)
    unless strayRows.isEmpty do
      IO.println s!"  NOTE: {strayRows.length} manifest canonical row(s) name a book outside the"
      IO.println s!"  production order.  They are checked in EVERY run rather than dropped:"
      for r in bullet (strayRows.map (fun r => s!"{r.prop}\t{r.decl}")) maxReport do
        IO.println r
      IO.println ""

  -- =========================================================== §0 ledger, for the sweep
  -- Published, not recomputed anywhere else: `tools/v7/source_scan.sh`'s advisory grep
  -- scopes itself from this file so that exactly one attribution rule exists.  Written
  -- AFTER §0's consistency checks have run, so a rejected attribution is never published
  -- as if it held.
  unless strip ledgerPath == "" do
    let mut rows : Array String := #[]
    rows := rows.push s!"# tools/v7/SourceScan.lean §0 partition ledger — book {book}, \
order [{String.intercalate ", " order}], partition {if doPartition then "ON" else "OFF"}"
    rows := rows.push "# module\tbook (- = unattributed)\tscanned|skipped"
    for m in allScopeMods do
      let b := (attrOf m).getD "-"
      rows := rows.push s!"{m}\t{b}\t{if coveredMod m then "scanned" else "skipped"}"
    IO.FS.writeFile ledgerPath (String.intercalate "\n" rows.toList ++ "\n")

  if partitionOnly then
    unless errs.isEmpty do
      IO.println s!"SOURCE SCAN §0 [{label}]: FAIL ({errs.length} finding line(s))"
      for e in errs do IO.println s!"  {e}"
      throwError "source scan §0 partition failed with {errs.length} finding line(s)"
    IO.println "PARTITION-ONLY RUN (SOURCE_SCAN_PARTITION_ONLY=1)."
    IO.println "  §0 ran; §A, §B and §C did NOT.  This run decides NOTHING about the trusted"
    IO.println "  path and is not evidence for it.  It exists to publish the module→book"
    IO.println "  ledger that scopes the advisory grep sweep in tools/v7/source_scan.sh."
    return

  -- =========================================================== §A per-canonical closure
  IO.println "== §A  Per-canonical axiom closure (Lean.collectAxioms) =="
  if strip manifest == "" then
    IO.println "  SKIPPED — SOURCE_SCAN_MANIFEST is empty (no canonical register for this run)."
    IO.println "  §B below is whole-scope and strictly stronger; §A is the per-proposition"
    IO.println "  attribution, not an independent criterion."
  else
    -- A canonical's proposition id names its book outright, so §A partitions exactly the
    -- way §0 does: this book's rows, every earlier book's, and any row whose book the
    -- production order does not name (checked here rather than dropped).
    let coveredRow (r : Canonical) : Bool :=
      if !doPartition then true
      else match bookRank order r.book with
        | some rk => rk <= myRank
        | none    => true
    let rows     := manifestRows.filter coveredRow
    let deferred := manifestRows.filter (fun r => !coveredRow r)
    IO.println s!"  manifest        : {manifest}"
    IO.println s!"  canonical roots : {rows.length} checked here, of {manifestRows.length} \
in the manifest"
    unless deferred.isEmpty do
      IO.println s!"  NOT checked here: {deferred.length} canonical(s) of later book(s) —"
      for r in bullet (deferred.map (fun r =>
          s!"{r.prop}\t{r.decl}\t(covered by: source_scan.sh --book {r.book})")) maxReport do
        IO.println r
    if rows.isEmpty then
      throwError "SOURCE SCAN §A: the manifest has {manifestRows.length} canonical row(s) \
but none of them belongs to book {book} or an earlier one.  An empty §A is not a pass."
    IO.println ""
    let mut sorryHits : List String := []
    let mut unsanctioned : List String := []
    for r in rows do
      match env.find? r.decl with
      | none =>
        errs := errs ++ [s!"§A: canonical declaration does not resolve: {r.decl} ({r.prop})"]
        IO.println s!"  {r.prop}\t{r.decl}\t(UNRESOLVED)\tFAIL"
      | some _ =>
        let ax ← Lean.Elab.Command.liftCoreM <| Lean.withEnv env <| Lean.collectAxioms r.decl
        let axs := (ax.qsort (fun a b => a.toString < b.toString)).toList
        let bad := axs.filter (fun a => !(sanctioned.contains a))
        let hasSorry := axs.contains ``sorryAx
        let shown := if axs.isEmpty then "(none)" else String.intercalate ", " (axs.map (·.toString))
        let verdict :=
          if hasSorry then "SORRY" else if bad.isEmpty then "OK" else "UNSANCTIONED"
        IO.println s!"  {r.prop}\t{r.decl}\t{shown}\t{verdict}"
        if hasSorry then sorryHits := sorryHits ++ [s!"{r.prop} ({r.decl})"]
        unless bad.isEmpty do
          unsanctioned := unsanctioned ++
            [s!"{r.prop} ({r.decl}): {String.intercalate ", " (bad.map (·.toString))}"]
    IO.println ""
    IO.println s!"  canonicals checked                    : {rows.length}"
    IO.println s!"  canonicals whose closure holds sorryAx: {sorryHits.length}"
    IO.println s!"  canonicals outside the sanctioned set : {unsanctioned.length}"
    unless sorryHits.isEmpty do
      errs := errs ++ [s!"§A: {sorryHits.length} canonical(s) depend on sorryAx"] ++
        bullet sorryHits maxReport
    unless unsanctioned.isEmpty do
      errs := errs ++ [s!"§A: {unsanctioned.length} canonical(s) depend on unsanctioned axioms"] ++
        bullet unsanctioned maxReport
  IO.println ""

  -- ====================================================== §B whole-scope axiom union
  IO.println "== §B  Whole-scope axiom union (every in-scope declaration, one traversal) =="
  if !doUnion then
    IO.println "  SKIPPED — SOURCE_SCAN_UNION=0.  This is the authoritative section; a run"
    IO.println "  with it skipped is NOT evidence for the trusted-path claim."
    errs := errs ++ ["§B: skipped by configuration — the run is not authoritative"]
  else
    let (axs, visited) := reachableAxioms env declNames
    let axList := (axs.toArray.qsort (fun a b => a.toString < b.toString)).toList
    let projectAxioms := axList.filter (fun a =>
      match env.const2ModIdx[a]? with
      | some mi => inScope roots (modNames[mi.toNat]!)
      | none    => false)
    let bad := axList.filter (fun a => !(sanctioned.contains a))
    let hasSorry := axList.contains ``sorryAx
    IO.println s!"  seeds (in-scope declarations) : {declNames.size}"
    IO.println s!"  constants visited             : {visited}"
    IO.println s!"  axiom union                   : \
{if axList.isEmpty then "(none)" else String.intercalate ", " (axList.map (·.toString))}"
    IO.println s!"  sorryAx reachable             : {if hasSorry then "YES  [FAIL]" else "no   [PASS]"}"
    IO.println s!"  project-declared axioms       : {projectAxioms.length}\
{if projectAxioms.isEmpty then "    [PASS]" else "    [FAIL]"}"
    for a in projectAxioms do IO.println s!"      {a}"
    IO.println s!"  outside the sanctioned set    : {bad.length}\
{if bad.isEmpty then "    [PASS]" else "    [FAIL]"}"
    for a in bad do IO.println s!"      {a}"
    -- Attribution: only paid for when something is actually wrong.
    unless bad.isEmpty do
      IO.println ""
      IO.println "  -- attributing each offending axiom to the declarations that reach it --"
      for a in bad do
        let mut carriers : List String := []
        for (n, m) in userDecls do
          let (axn, _) := reachableAxioms env #[n]
          if axn.contains a then carriers := carriers ++ [s!"{n}\t{m}"]
        IO.println s!"    {a}: {carriers.length} in-scope declaration(s)"
        for c in bullet carriers maxReport do IO.println c
        errs := errs ++
          [s!"§B: axiom {a} is reachable from {carriers.length} in-scope declaration(s)"] ++
          bullet carriers maxReport
    if hasSorry && bad.isEmpty then
      errs := errs ++ ["§B: sorryAx is reachable from the in-scope declarations"]
    unless projectAxioms.isEmpty do
      errs := errs ++
        [s!"§B: {projectAxioms.length} axiom(s) are declared by the project itself"] ++
        bullet (projectAxioms.map (·.toString)) maxReport
  IO.println ""

  -- ================================================= §C declaration-kind enumeration
  IO.println "== §C  Declaration-kind enumeration (axiom / unsafe / partial / opaque) =="
  let mut axiomDecls : List String := []
  let mut unsafeUser : List String := []
  let mut unsafeGen  : List String := []
  let mut partialUser : List String := []
  let mut partialGen  : List String := []
  let mut opaqueUser : List String := []
  let mut opaqueGen  : List String := []
  for (n, m) in decls do
    let some ci := env.find? n | continue
    let internal := n.isInternalDetail
    let row := s!"{n}\t{m}"
    match ci with
    | .axiomInfo _ => axiomDecls := axiomDecls ++ [row]
    | .opaqueInfo _ =>
      -- A `partial def` is registered as an `opaque` constant paired with an unsafe
      -- `._unsafe_rec` companion; a plain `opaque` has no companion.  Distinguishing them
      -- by the companion is a fact about the environment, not a guess about the syntax.
      let isPartialDef := env.contains (n ++ `_unsafe_rec)
      if isPartialDef then
        if internal then partialGen := partialGen ++ [row]
        else partialUser := partialUser ++ [row]
      else if internal then opaqueGen := opaqueGen ++ [row]
      else opaqueUser := opaqueUser ++ [row]
    | .defnInfo v =>
      match v.safety with
      | .unsafe  => if internal then unsafeGen := unsafeGen ++ [row]
                    else unsafeUser := unsafeUser ++ [row]
      | .partial => if internal then partialGen := partialGen ++ [row]
                    else partialUser := partialUser ++ [row]
      | .safe    => pure ()
    | _ =>
      if ci.isUnsafe then
        if internal then unsafeGen := unsafeGen ++ [row] else unsafeUser := unsafeUser ++ [row]
  IO.println s!"  project `axiom` declarations        : {axiomDecls.length}\
{if axiomDecls.isEmpty then "    [PASS]" else "    [FAIL]"}"
  for r in bullet axiomDecls maxReport do IO.println r
  IO.println s!"  user-written `unsafe`               : {unsafeUser.length}\
{if unsafeUser.isEmpty then "    [PASS]" else "    [FAIL]"}"
  for r in bullet unsafeUser maxReport do IO.println r
  IO.println s!"  user-written `partial`              : {partialUser.length}\
{if partialUser.isEmpty then "    [PASS]" else "    [FAIL]"}"
  for r in bullet partialUser maxReport do IO.println r
  IO.println s!"  user-written `opaque`               : {opaqueUser.length}\
{if opaqueUser.isEmpty then "    [PASS]" else "    [FAIL]"}"
  for r in bullet opaqueUser maxReport do IO.println r
  IO.println s!"  compiler-generated unsafe (internal): {unsafeGen.length}    [informational]"
  for r in bullet unsafeGen maxReport do IO.println r
  IO.println s!"  compiler-generated partial (internal): {partialGen.length}   [informational]"
  for r in bullet partialGen maxReport do IO.println r
  IO.println s!"  compiler-generated opaque (internal): {opaqueGen.length}    [informational]"
  for r in bullet opaqueGen maxReport do IO.println r
  IO.println ""
  IO.println "  Internal entries are `._unsafe_rec` companions and similar compiler artefacts."
  IO.println "  They carry no trust weight: nothing in §A or §B reaches them, and the kernel"
  IO.println "  never sees them.  They are printed so the number is not silently suppressed."
  IO.println ""

  unless axiomDecls.isEmpty do
    errs := errs ++ [s!"§C: {axiomDecls.length} `axiom` declaration(s) in scope"] ++
      bullet axiomDecls maxReport
  unless unsafeUser.isEmpty do
    errs := errs ++ [s!"§C: {unsafeUser.length} user-written `unsafe` declaration(s) in scope"] ++
      bullet unsafeUser maxReport
  unless partialUser.isEmpty do
    errs := errs ++ [s!"§C: {partialUser.length} user-written `partial` declaration(s) in scope"] ++
      bullet partialUser maxReport
  unless opaqueUser.isEmpty do
    errs := errs ++ [s!"§C: {opaqueUser.length} user-written `opaque` declaration(s) in scope"] ++
      bullet opaqueUser maxReport

  -- ============================================ what this run did NOT check
  -- The house pattern of `tools/v7/r5_fidelity_check.py --skeleton-only`: a scoped run
  -- prints its own omissions, so a PASS can never be mistaken for a whole-package PASS.
  IO.println "WHAT THIS RUN DID NOT CHECK"
  IO.println "---------------------------------------------------------------------------"
  if !doPartition then
    IO.println "  Nothing was scoped away: the partition is OFF and every in-scope module of"
    IO.println "  this package was walked."
  else
    if skippedMods.isEmpty then
      IO.println s!"  No module was scoped away: book {book} is the last book in the production"
      IO.println s!"  order [{String.intercalate ", " order}], so this run covers the whole package."
    else
      IO.println s!"  {skippedMods.size} module(s) / {skippedDecls} declaration(s) of LATER \
book(s) were not walked."
      IO.println "  They are named in §0 above, each with the run that does cover it.  Their"
      IO.println "  `sorry`s, axioms and opaques are NOT decided by this run in either direction."
    IO.println s!"  Every other in-scope module — this book's, every earlier book's, and every"
    IO.println s!"  unattributed one — was walked: {scopeMods.size} module(s), {decls.size} \
declaration(s)."
  IO.println "  Never this tool's, in any mode: instance inhabitation (Book_ModelTrustCheck),"
  IO.println "  statement fidelity (r5_fidelity_check.py), proof order (r6_order_audit.sh)."
  IO.println ""

  -- =============================================================== verdict
  if errs.isEmpty then
    IO.println s!"SOURCE SCAN [{label}]: PASS — zero sorry, zero project axiom, zero unsafe, \
zero partial, zero opaque, by environment walk over {scopeMods.size} module(s) / \
{decls.size} declaration(s)\
{if doPartition then s!" attributed to book {book} or earlier, or to no book" else ""}."
  else
    IO.println s!"SOURCE SCAN [{label}]: FAIL ({errs.length} finding line(s))"
    for e in errs do IO.println s!"  {e}"
    throwError "source scan failed with {errs.length} finding line(s)"
