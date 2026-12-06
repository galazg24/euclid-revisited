/-
GENERATED FILE — DO NOT EDIT.  Regenerate with:

    python3 tools/book-ii/gen_successors.py --write

Book II ADDITIVE SUCCESSOR to the PROTECTED checker `tools/v7/R6_OrderAudit.lean`.

WHY IT EXISTS.  The Book I freeze restoration reverts `elements/Elements.lean`, and that
file's trailing `import Elements.BookII` is the ONLY edge putting Book II's modules into the
elaborated environment.  A protected checker's `import Elements` line cannot be changed, so
after restoration it walks Book I's environment and reports PASS under Book II's name,
exit 0, silently.  A shell wrapper could not have fixed that: it inherits the wrapped file's
hard-coded import list verbatim.  Hence a new `.lean` file, with the Book II import added.

WHAT IS DIFFERENT FROM THE ORIGINAL.  This header; exactly these import line(s), inserted
immediately after the unique line `import Elements`:

    import Elements.BookII

and 19 DECLARED PATCH(ES) to the body, each pinning its exact old text, its exact
new text and its reason in `tools/book-ii/successor_patches.py`:

    P1  document the five book variables this scan now reads, and the false pass the literals produced
    P2  numOfDecl takes the book's declaration-family prefix; it split on the literal "prop_I_", so no declaration of any other book was ever numbered
    P3  parseManifest selects the scanned book's canonical rows; the doc-comment's "this whole file is Book I specific" no longer holds
    P4  the row selector is `roman ++ "."` and the numeral is dropped by its length, never by the literal 2: "II.7".startsWith "I." is false, so every Book II row was dropped before anything was measured
    P5  read R6_BOOK_ROMAN / R6_PROP_PREFIX / R6_N_PROPS, and the per-book O1 spot-check root, each defaulting to Book I's value
    P6  select the scanned book's rows out of the manifest
    P7  the C1 row count and the exactly-once range come from R6_N_PROPS, not from the literals 48 and [1:49]
    P8  C1 duplicate-row message carries the scanned book's numeral
    P9  the C1 range test uses R6_N_PROPS
    P10  C1 resolution message carries the scanned book's numeral
    P11  C1 theorem-kind message carries the scanned book's numeral
    P12  the C1 summary line names the scanned book's range
    P13  the canonical roll-call names the scanned book's proposition ids
    P14  O1 binder failures carry the scanned book's numeral
    P15  the O1 root-closure spot-check becomes per-book configuration (R6_O1_ROOT / R6_O1_EXPECTED_CLOSURE); a book that declares none gets an explicit GAP line, never a silent skip and never Book I's root audited under its name
    P16  the spot-check's required-content line is built from the configured closure, and its failure messages name the configured root
    P17  O2 forward-pair messages carry the scanned book's numeral
    P18  the O1 root-closure spot-check's forbidden-binder list becomes per-book configuration (R6_O1_ROOT_FORBIDDEN_BINDERS); Book I's list contains Elements.ElemParallel, which every Book II canonical legitimately binds, so the inherited list is unsatisfiable for any Book II root
    P19  the spot-check root's binder test uses the configured list rather than the forbiddenBinders literal

Nothing else.  `python3 tools/book-ii/successor_identity_check.py` reconstructs this file
from the pinned blob plus that table and FAILS if one byte differs, so nothing undeclared
can ride along.

SOURCE      tools/v7/R6_OrderAudit.lean
  git blob  29f5c9d24abbb38d50d793a0d156c498c91ac7c7
  sha256    d3ed17f37aa48464174fa55bdfdbd1c332a182c8da1a73fb64e439cdcf8758cf
  pinned at book-ii/repair-v2 ed441a2; read with `git cat-file blob`, NOT from the worktree, so the
            freeze restoration cannot move the input under the generator's feet (cf. R4.4).

CRITERIA THIS SERVES (Book II)   C1, C14-II, O1, O2
RUN IT                           cd elements && lake env lean ../tools/book-ii/R6_OrderAudit_II.lean
-/

/-
WS-R6 — canonical order audit (O1 and O2), committed and reusable.

The V7 freeze package recorded its O1/O2 evidence as two out-of-repo scratch scans
(`docs/book-i-v7-freeze/validation/O1-prop_I_12-direct-check.SOURCE.lean.txt`,
`O2-canonical-direct-scan.SOURCE.lean.txt`) and flagged, in its own §4.3 "where this
package could be wrong", that they were never committed as tooling and that their
canonical root list was a hand-copied literal.  This file discharges that debt:

  * the closure algorithm is the one of `tools/lean/I8DependencyAudit.lean` (and of the
    two archived scratch scans) verbatim — `ConstantInfo.value? (allowOpaque := true)`
    over type and proof term, iterated to a fixed point;
  * the canonical root list is **read from `docs/v7-manifest/MANIFEST.tsv` at elaboration
    time**, not transcribed, so a redesignation (WS-R1/R2 moved I.5 and I.34 to
    `prop_I_5_full` / `prop_I_34_full`) cannot leave the scan measuring a stale set;
  * it is one command, it exits non-zero on any failure, and it reports:

      C1-mechanism : 48 canonical rows, numbers I.1–I.48 each exactly once, every
                     canonical declaration resolving exactly once in the environment
      O1           : the actual-proof closure of the canonical I.12 root, its numbered
                     content, and the named-hypothesis binder check on all 48 roots
      O2           : for each canonical root, whether any OTHER canonical declaration
                     with a strictly higher number occurs in its closure

Run (from the repository root, `elements` built):

    (cd elements && lake env lean ../tools/v7/R6_OrderAudit.lean)

or via `tools/v7/r6_order_audit.sh`.  `R6_MANIFEST` overrides the manifest path
(default `../docs/v7-manifest/MANIFEST.tsv`, i.e. relative to `elements/`).

THE BOOK IS NOT BAKED IN (method/TOOLING/TOOLING-SPEC.md item 6).  Five Book I facts used to
be literals here; each is now an environment read defaulting to Book I's value, so the direct
invocation above is byte-for-byte unchanged.  `tools/book-ii/r6_order_audit.sh` exports the
first three from `books/<slug>/book.toml`:

    R6_BOOK_ROMAN           roman numeral in proposition ids    I
    R6_PROP_PREFIX          canonical declaration prefix        prop_I
    R6_N_PROPS              proposition count                   48
    R6_O1_ROOT              O1 spot-check root, this book       12  (empty for other books)
    R6_O1_EXPECTED_CLOSURE  its required numbered content       1,2,3,5,7,8,12

WHY THIS MATTERS, MEASURED.  While `R6_PROP_PREFIX` and `R6_BOOK_ROMAN` were the literals
`prop_I_` and `I.`, this file selected ZERO rows of any book but the first: run with a Book
II manifest it read Book I's 48 rows out of it, audited Book I, and exited 0 under Book II's
name -- C1, C14-II, O1 and O2 unserved and green.  The O1 spot-check root is per-book
configuration rather than a default, because Book I's I.12 closure is a fact about Book I;
a book that supplies none is told so explicitly and the check is reported as a GAP.

Proves nothing and modifies nothing; imports only `Elements` and `Lean`.
-/
import Lean
import Elements
import Elements.BookII

open Lean

namespace R6OrderAudit

/-- Every constant occurring in an expression. -/
partial def constantsIn (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => constantsIn a (constantsIn f acc)
  | .lam _ t b _ | .forallE _ t b _ => constantsIn b (constantsIn t acc)
  | .letE _ t v b _ => constantsIn b (constantsIn v (constantsIn t acc))
  | .mdata _ b | .proj _ _ b => constantsIn b acc
  | _ => acc

/-- Constants used directly by a declaration: its type *and* its value.  `allowOpaque := true`
is what makes theorem proof terms visible; with the default `false` every `theorem` looks
like a leaf (the defect WS-R3 repaired in the impact scanner). -/
def directConstants (ci : ConstantInfo) : NameSet :=
  let fromType := constantsIn ci.type
  match ci.value? true with
  | some value => constantsIn value fromType
  | none => fromType

/-- Transitive closure to a fixed point. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
      if seen.contains n then closure env rest seen
      else
        let seen := seen.insert n
        match env.find? n with
        | none => closure env rest seen
        | some ci => closure env ((directConstants ci).toList ++ rest) seen

/-- Constants occurring in the binders (telescope domains) of a declaration's type. -/
partial def splitForall (e : Expr) (acc : NameSet := {}) : NameSet × Expr :=
  match e with
  | .forallE _ t b _ => splitForall b (constantsIn t acc)
  | _ => (acc, e)

def binderConstants (env : Environment) (root : Name) : NameSet :=
  match env.find? root with
  | none => {}
  | some ci => (splitForall ci.type).1

/-- The plane-wide `Prop`-valued named hypotheses of the development.  A canonical
declaration carrying one of these in a binder is an O1/C7 failure. -/
def forbiddenBinders : List String :=
  ["Elements.ElemParallel", "Elements.SSSHyp", "Elements.AngleTransferHyp",
   "Elements.TriIneqHyp", "Elements.EquidistOffLineHyp", "Elements.SegNondegHyp",
   "Elements.ApexHyp", "Elements.SquareLtHyp", "Elements.I18Hyp"]

/-- `ElemParallel` is a *legitimate* interface for the Postulate-5 carriers (I.29 onwards);
it is only the named-hypothesis classes that must never bind.  Kept separate so the O1
binder check and the C10 Postulate-5 boundary check do not contaminate each other. -/
def namedHypothesisBinders : List String :=
  forbiddenBinders.filter (· != "Elements.ElemParallel")

def strToName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n p => Name.mkStr n p) Name.anonymous

/-- The numbered proposition a declaration belongs to, if any.  With `pfx = "prop_I"`:
`Elements.prop_I_5_under_base` ↦ `5`, `EuclidOrderI8.prop_I_8_euclid_order` ↦ `8`,
`Elements.prop_I_12.match_1_1` ↦ `12`.

`pfx` is the book's canonical declaration prefix (`R6_PROP_PREFIX`, i.e. `book.toml`'s
`prop_prefix`), Book I's `prop_I` by default.  It was the literal `"prop_I_"`, which made
every numbered-proposition question below -- O1's closure content and the whole O2 forward-
pair census -- return the empty answer for any book but the first. -/
def numOfDecl (pfx : String) (n : Name) : Option Nat :=
  match n.toString.splitOn (pfx ++ "_") with
  | _ :: rest :: _ =>
      let digits := rest.takeWhile Char.isDigit
      if digits.isEmpty then none else digits.toNat?
  | _ => none

structure Row where
  num  : Nat
  decl : Name
  deriving Inhabited

/-- Read the `canonical` rows of `MANIFEST.tsv` belonging to the book under scan: column 2
is `<roman>.<n>`, column 3 the canonical Lean declaration name.  The manifest's `[canonical]`
section is the union over every book in the compiled environment, so another book's row is
skipped rather than mis-parsed as this one's.

`roman` is `R6_BOOK_ROMAN` (`book.toml`'s `book_roman`), Book I's `I` by default.  The
selection is exact in both directions: `"I."` does not prefix `"II.1"` (the second character
is `I`, not `.`) and `"II."` does not prefix `"I.1"`. -/
def parseManifest (roman : String) (content : String) : Except String (List Row) := do
  let mut rows : List Row := []
  for line in content.splitOn "\n" do
    match line.splitOn "\t" with
    | "canonical" :: prop :: nm :: _ =>
        if prop.startsWith (roman ++ ".") then
          -- drop the numeral and its dot, never a literal 2: "II.12" ↦ "12"
          let numStr := prop.drop (roman.length + 1)
          match numStr.toNat? with
          | some k => rows := rows ++ [{ num := k, decl := strToName nm }]
          | none   => throw s!"unparseable proposition field in manifest row: {prop}"
        else
          pure ()
    | _ => pure ()
  return rows

def sortedNames (s : List Name) : List Name :=
  (s.toArray.qsort (fun a b => a.toString < b.toString)).toList

run_cmd do
  let env ← Lean.Elab.Command.liftCoreM Lean.getEnv
  let mpath := (← IO.getEnv "R6_MANIFEST").getD "../docs/v7-manifest/MANIFEST.tsv"
  -- THE BOOK IS NOT BAKED IN.  Each read defaults to Book I's value, so a direct invocation
  -- with no environment prints exactly what this scan has always printed; the driver
  -- `tools/book-ii/r6_order_audit.sh` exports them from books/<slug>/book.toml.
  let roman      := (← IO.getEnv "R6_BOOK_ROMAN").getD "I"
  let propPrefix := (← IO.getEnv "R6_PROP_PREFIX").getD "prop_I"
  let nProps     := (((← IO.getEnv "R6_N_PROPS").getD "48").toNat?).getD 48
  -- The O1 root-closure spot-check is a PER-BOOK obligation, not a universal one: Book I's
  -- is I.12's actual-proof closure, a fact about Book I.  A book that names no root of its
  -- own gets an explicit NOT CONFIGURED line -- never a silent skip, and never Book I's
  -- root audited under another book's name.
  let o1RootS    := (← IO.getEnv "R6_O1_ROOT").getD (if roman == "I" then "12" else "")
  let o1ExpS     := (← IO.getEnv "R6_O1_EXPECTED_CLOSURE").getD
                      (if roman == "I" then "1,2,3,5,7,8,12" else "")
  -- Which classes the spot-check ROOT may not bind.  Default: `forbiddenBinders`, so an
  -- un-named invocation prints exactly what it has always printed.
  --
  -- WHY THIS IS PER-BOOK, MEASURED.  `forbiddenBinders` contains `Elements.ElemParallel`,
  -- and part (a) above already excludes it from the per-root check precisely because it is a
  -- legitimate interface.  The spot-check kept it, and that is satisfiable only for a root
  -- that is Postulate-5 NEUTRAL: 19 of Book I's own 48 canonicals bind `ElemParallel`
  -- (I.29-I.30, I.32-I.48; measured), and Book I passes only because its configured root I.12
  -- is one of the 29 that do not.  Book II has no such root: all fourteen canonicals bind it
  -- (measured), because `ElemParallel` is one of the twelve DECLARED BASE CLASSES the book
  -- inherits and every Book II proposition is about parallelograms.  Book II's
  -- Postulate-5 strength is measured by C10 in its adapted direct-invocation mode (decision
  -- D6), not by a binder list -- see books/book-ii/book.toml's `boundary_semantics`.
  -- A book that names no list of its own gets Book I's.
  let o1BinS     := (← IO.getEnv "R6_O1_ROOT_FORBIDDEN_BINDERS").getD ""
  let o1Forbidden : List String :=
    if o1BinS.isEmpty then forbiddenBinders
    else (o1BinS.splitOn ",").filterMap (fun t =>
           let t := t.trimAscii.toString
           if t.isEmpty then none else some t)
  let content ← IO.FS.readFile mpath
  let rows ← match parseManifest roman content with
    | .ok rs => pure rs
    | .error e => throwError e
  let mut errs : List String := []

  IO.println s!"R6 CANONICAL ORDER AUDIT"
  IO.println s!"manifest      : {mpath}"
  IO.println s!"canonical rows: {rows.length}"
  IO.println ""

  -- ---------------------------------------------------------------- C1 mechanism
  IO.println "== C1 mechanism: canonical designation uniqueness and resolution =="
  if rows.length != nProps then
    errs := errs ++ [s!"C1: expected {nProps} canonical rows, found {rows.length}"]
  for k in [1:nProps+1] do
    let hits := rows.filter (·.num == k)
    if hits.length != 1 then
      errs := errs ++ [s!"C1: {roman}.{k} has {hits.length} canonical rows (expected exactly 1)"]
  for r in rows do
    if r.num < 1 || r.num > nProps then
      errs := errs ++ [s!"C1: canonical row out of range: {roman}.{r.num} ({r.decl})"]
    match env.find? r.decl with
    | none => errs := errs ++ [s!"C1: canonical declaration does not resolve: {r.decl} ({roman}.{r.num})"]
    | some ci =>
      unless ci matches .thmInfo _ do
        errs := errs ++ [s!"C1: canonical declaration {r.decl} ({roman}.{r.num}) is not a theorem"]
  let names := rows.map (·.decl)
  for r in rows do
    let dup := names.filter (· == r.decl)
    if dup.length != 1 then
      errs := errs ++ [s!"C1: canonical declaration {r.decl} designated for {dup.length} propositions"]
  IO.println s!"  rows                        : {rows.length}"
  IO.println s!"  numbers {roman}.1-{roman}.{nProps} exactly once: {if rows.length == nProps then "checked" else s!"NOT {nProps} ROWS"}"
  IO.println s!"  distinct declarations       : {(names.eraseDups).length}"
  IO.println s!"  all resolve as theorems     : {if errs.isEmpty then "YES" else "SEE FAILURES"}"
  IO.println ""
  for r in rows do
    IO.println s!"  {roman}.{r.num}\t{r.decl}"
  IO.println ""

  -- ---------------------------------------------------------------- O1
  IO.println "== O1: canonical dependency / order audit =="
  -- (a) named-hypothesis binder check on every canonical root
  let mut binderFailures : List String := []
  for r in rows do
    let bs := binderConstants env r.decl
    let hit := namedHypothesisBinders.filter (fun c => bs.contains (strToName c))
    unless hit.isEmpty do
      binderFailures := binderFailures ++
        [s!"{roman}.{r.num} ({r.decl}) binds " ++ String.intercalate ", " hit]
  if binderFailures.isEmpty then
    IO.println "  named-hypothesis binders on canonical roots : none  [PASS]"
  else
    errs := errs ++ (binderFailures.map (fun s => "O1: " ++ s))
    for f in binderFailures do IO.println s!"  [FAIL] {f}"

  -- (b) this book's root-closure spot-check (Book I: the I.12 actual-proof closure)
  if o1RootS.isEmpty then
    IO.println s!"  root-closure spot-check                     : NOT CONFIGURED for Book {roman}"
    IO.println "  GAP, NOT A PASS: no root closure was measured for this book.  Set R6_O1_ROOT"
    IO.println "  and R6_O1_EXPECTED_CLOSURE (from books/<slug>/book.toml) to obtain one."
  else
    let o1Root := (o1RootS.toNat?).getD 0
    let expected : List Nat :=
      (o1ExpS.splitOn ",").filterMap (fun t => (t.trimAscii.toString).toNat?)
    if o1Root == 0 then
      errs := errs ++ [s!"O1: R6_O1_ROOT is not a positive number: {o1RootS}"]
    else if expected.isEmpty then
      errs := errs ++ [s!"O1: R6_O1_ROOT={o1Root} but R6_O1_EXPECTED_CLOSURE is empty or unparseable: {o1ExpS}"]
    else
      match rows.find? (·.num == o1Root) with
      | none => errs := errs ++ [s!"O1: no canonical {roman}.{o1Root} row in the manifest"]
      | some r12 =>
        let cl := closure env [r12.decl]
        let props := sortedNames (cl.toList.filter (fun d => (numOfDecl propPrefix d).isSome))
        let nums := ((props.filterMap (numOfDecl propPrefix)).eraseDups.toArray.qsort (· < ·)).toList
        IO.println s!"  ROOT (canonical {roman}.{o1Root})                       : {r12.decl}"
        IO.println (s!"  propositions in closure (incl. self/helpers): " ++
          String.intercalate ", " (props.map (·.toString)))
        IO.println (s!"  numbered content of the closure             : " ++
          String.intercalate ", " (nums.map (fun k => s!"{roman}.{k}")))
        let reqStr := "{" ++ String.intercalate ","
          ((expected.filter (· != o1Root)).map (fun k => s!"{roman}.{k}")) ++ "}"
        if nums == expected then
          IO.println s!"  vs required {reqStr} (+self {roman}.{o1Root}) : EXACT  [PASS]"
        else
          errs := errs ++ [s!"O1: {roman}.{o1Root} numbered closure is {nums}, expected {expected}"]
          IO.println s!"  vs required {expected} : MISMATCH  [FAIL]"
        let bs := binderConstants env r12.decl
        let hit := o1Forbidden.filter (fun c => bs.contains (strToName c))
        IO.println (s!"  ASSUMED (root binders)                      : " ++
          (if hit.isEmpty then "none  [PASS]" else String.intercalate ", " hit ++ "  [FAIL]"))
        unless hit.isEmpty do
          errs := errs ++ [s!"O1: canonical {roman}.{o1Root} root binds {hit}"]
  IO.println ""

  -- ---------------------------------------------------------------- O2
  IO.println "== O2: canonical forward numbered-proposition pairs =="
  let mut pairs : List String := []
  for r in rows do
    match env.find? r.decl with
    | none => pure ()   -- already reported by C1
    | some _ =>
      let cl := closure env [r.decl]
      let hits := rows.filter (fun s => s.num > r.num && cl.contains s.decl)
      unless hits.isEmpty do
        pairs := pairs ++
          [s!"{roman}.{r.num} ({r.decl}) -> " ++
            String.intercalate ", " (hits.map (fun s => s!"{roman}.{s.num} ({s.decl})"))]
  IO.println s!"  canonical roots checked          : {rows.length}"
  IO.println s!"  canonical forward pairs          : {pairs.length}"
  if pairs.isEmpty then
    IO.println "  zero canonical forward numbered-proposition pairs  [O2 PASS]"
  else
    for p in pairs do IO.println s!"  FORWARD PAIR: {p}"
    errs := errs ++ (pairs.map (fun p => "O2: forward pair " ++ p))
  IO.println ""

  -- ---------------------------------------------------------------- verdict
  if errs.isEmpty then
    IO.println "R6 ORDER AUDIT: PASS (C1 mechanism, O1, O2 = 0)"
  else
    IO.println s!"R6 ORDER AUDIT: FAIL ({errs.length})"
    for e in errs do IO.println s!"  {e}"
    throwError "R6 order audit failed with {errs.length} failure(s); see the report above"

end R6OrderAudit
