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

Proves nothing and modifies nothing; imports only `Elements` and `Lean`.
-/
import Lean
import Elements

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

/-- The numbered proposition a declaration belongs to, if any: `Elements.prop_I_5_under_base`
↦ `5`, `EuclidOrderI8.prop_I_8_euclid_order` ↦ `8`, `Elements.prop_I_12.match_1_1` ↦ `12`. -/
def numOfDecl (n : Name) : Option Nat :=
  match n.toString.splitOn "prop_I_" with
  | _ :: rest :: _ =>
      let digits := rest.takeWhile Char.isDigit
      if digits.isEmpty then none else digits.toNat?
  | _ => none

structure Row where
  num  : Nat
  decl : Name
  deriving Inhabited

/-- Read the `canonical` rows of `MANIFEST.tsv`: column 2 is `I.<n>`, column 3 the
canonical Lean declaration name. -/
def parseManifest (content : String) : Except String (List Row) := do
  let mut rows : List Row := []
  for line in content.splitOn "\n" do
    match line.splitOn "\t" with
    | "canonical" :: prop :: nm :: _ =>
        let numStr := prop.drop 2   -- "I.12" ↦ "12"
        match numStr.toNat? with
        | some k => rows := rows ++ [{ num := k, decl := strToName nm }]
        | none   => throw s!"unparseable proposition field in manifest row: {prop}"
    | _ => pure ()
  return rows

def sortedNames (s : List Name) : List Name :=
  (s.toArray.qsort (fun a b => a.toString < b.toString)).toList

run_cmd do
  let env ← Lean.Elab.Command.liftCoreM Lean.getEnv
  let mpath := (← IO.getEnv "R6_MANIFEST").getD "../docs/v7-manifest/MANIFEST.tsv"
  let content ← IO.FS.readFile mpath
  let rows ← match parseManifest content with
    | .ok rs => pure rs
    | .error e => throwError e
  let mut errs : List String := []

  IO.println s!"R6 CANONICAL ORDER AUDIT"
  IO.println s!"manifest      : {mpath}"
  IO.println s!"canonical rows: {rows.length}"
  IO.println ""

  -- ---------------------------------------------------------------- C1 mechanism
  IO.println "== C1 mechanism: canonical designation uniqueness and resolution =="
  if rows.length != 48 then
    errs := errs ++ [s!"C1: expected 48 canonical rows, found {rows.length}"]
  for k in [1:49] do
    let hits := rows.filter (·.num == k)
    if hits.length != 1 then
      errs := errs ++ [s!"C1: I.{k} has {hits.length} canonical rows (expected exactly 1)"]
  for r in rows do
    if r.num < 1 || r.num > 48 then
      errs := errs ++ [s!"C1: canonical row out of range: I.{r.num} ({r.decl})"]
    match env.find? r.decl with
    | none => errs := errs ++ [s!"C1: canonical declaration does not resolve: {r.decl} (I.{r.num})"]
    | some ci =>
      unless ci matches .thmInfo _ do
        errs := errs ++ [s!"C1: canonical declaration {r.decl} (I.{r.num}) is not a theorem"]
  let names := rows.map (·.decl)
  for r in rows do
    let dup := names.filter (· == r.decl)
    if dup.length != 1 then
      errs := errs ++ [s!"C1: canonical declaration {r.decl} designated for {dup.length} propositions"]
  IO.println s!"  rows                        : {rows.length}"
  IO.println s!"  numbers I.1-I.48 exactly once: {if rows.length == 48 then "checked" else "NOT 48 ROWS"}"
  IO.println s!"  distinct declarations       : {(names.eraseDups).length}"
  IO.println s!"  all resolve as theorems     : {if errs.isEmpty then "YES" else "SEE FAILURES"}"
  IO.println ""
  for r in rows do
    IO.println s!"  I.{r.num}\t{r.decl}"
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
        [s!"I.{r.num} ({r.decl}) binds " ++ String.intercalate ", " hit]
  if binderFailures.isEmpty then
    IO.println "  named-hypothesis binders on canonical roots : none  [PASS]"
  else
    errs := errs ++ (binderFailures.map (fun s => "O1: " ++ s))
    for f in binderFailures do IO.println s!"  [FAIL] {f}"

  -- (b) the I.12 actual-proof closure
  match rows.find? (·.num == 12) with
  | none => errs := errs ++ ["O1: no canonical I.12 row in the manifest"]
  | some r12 =>
    let cl := closure env [r12.decl]
    let props := sortedNames (cl.toList.filter (fun d => (numOfDecl d).isSome))
    let nums := ((props.filterMap numOfDecl).eraseDups.toArray.qsort (· < ·)).toList
    IO.println s!"  ROOT (canonical I.12)                       : {r12.decl}"
    IO.println (s!"  propositions in closure (incl. self/helpers): " ++
      String.intercalate ", " (props.map (·.toString)))
    IO.println (s!"  numbered content of the closure             : " ++
      String.intercalate ", " (nums.map (fun k => s!"I.{k}")))
    let expected : List Nat := [1, 2, 3, 5, 7, 8, 12]   -- {I.1,I.2,I.3,I.5,I.7,I.8} + I.12 itself
    if nums == expected then
      IO.println "  vs required {I.1,I.2,I.3,I.5,I.7,I.8} (+self I.12) : EXACT  [PASS]"
    else
      errs := errs ++ [s!"O1: I.12 numbered closure is {nums}, expected {expected}"]
      IO.println s!"  vs required {expected} : MISMATCH  [FAIL]"
    let bs := binderConstants env r12.decl
    let hit := forbiddenBinders.filter (fun c => bs.contains (strToName c))
    IO.println (s!"  ASSUMED (root binders)                      : " ++
      (if hit.isEmpty then "none  [PASS]" else String.intercalate ", " hit ++ "  [FAIL]"))
    unless hit.isEmpty do
      errs := errs ++ [s!"O1: canonical I.12 root binds {hit}"]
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
          [s!"I.{r.num} ({r.decl}) -> " ++
            String.intercalate ", " (hits.map (fun s => s!"I.{s.num} ({s.decl})"))]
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
