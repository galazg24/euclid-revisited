import Lean
import Euclid

/-!
# AUDIT TOOL — `#sweep` (Axiom-5 consumption) and `#contsweep` (`ContinuityPlane` field consumption)

Not part of the build (see `lean/tools/README.md`).  Run with:
`cd lean && lake build && lake env lean tools/Sweep.lean`

**GOTCHA (Lean v4.31):** `ConstantInfo.value?` SILENTLY DROPS THEOREM BODIES.  `valOf` below
matches `.thmInfo` explicitly for that reason; without it the computed closure is types-only and
every answer comes back falsely clean.  Preserve that if you adapt this file.
-/

/-!
AUDIT TOOL. FULL SWEEP: for every declaration originating in `Euclid.Angles` and
`Euclid.Pythagoras`, classify it as
  * TOUCHES  — its proof term transitively reaches `EuclidPlane.parallel_postulate`
               (as a constant, via the bridge, or as a raw `Expr.proj` on field #3), or
  * HYP      — it mentions the `ParallelPostulate` Prop (explicit hypothesis), or
  * NEUTRAL  — neither.
Also reports which declarations transitively reach each `ContinuityPlane` field.
-/

open Lean

def valOf : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

partial def collectExpr (e : Expr) (acc : Std.HashSet Name × Std.HashSet (Name × Nat)) :
    Std.HashSet Name × Std.HashSet (Name × Nat) :=
  match e with
  | Expr.const n _ => (acc.1.insert n, acc.2)
  | Expr.app f a => collectExpr a (collectExpr f acc)
  | Expr.lam _ t b _ => collectExpr b (collectExpr t acc)
  | Expr.forallE _ t b _ => collectExpr b (collectExpr t acc)
  | Expr.letE _ t v b _ => collectExpr b (collectExpr v (collectExpr t acc))
  | Expr.mdata _ b => collectExpr b acc
  | Expr.proj s i b => let acc := collectExpr b acc; (acc.1, acc.2.insert (s, i))
  | _ => acc

partial def transDeps (env : Environment) (start : Name) :
    Std.HashSet Name × Std.HashSet (Name × Nat) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut acc : Std.HashSet Name × Std.HashSet (Name × Nat) := ({}, {})
  let mut todo : Array Name := #[start]
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if !seen.contains n then
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let acc1 := collectExpr ci.type acc
        acc := match valOf ci with | some v => collectExpr v acc1 | none => acc1
        for c in acc.1 do
          if !seen.contains c then todo := todo.push c
  return acc

open Elab Command in
elab "#sweep " modId:ident : command => do
  let env ← getEnv
  let modName := modId.getId
  let some modIdx := env.getModuleIdx? modName
    | throwError "no module {modName}"
  let fields := getStructureFields env `Euclid.EuclidPlane
  let some ppIdx := fields.findIdx? (· == `parallel_postulate) | throwError "no field"
  let contFields := getStructureFields env `Euclid.ContinuityPlane
  let mut touches : Array Name := #[]
  let mut hyp : Array Name := #[]
  let mut neutral : Array Name := #[]
  let mut contUse : Array (Name × Array Name) := #[]
  let mut total := 0
  for (n, _) in env.constants.toList do
    if env.getModuleIdxFor? n == some modIdx && !n.isInternal then
      -- only user-facing theorems/defs, skip auto-generated
      if (n.toString.splitOn "._").length > 1 then continue
      total := total + 1
      let (cs, pjs) := transDeps env n
      let byConst := cs.contains `Euclid.EuclidPlane.parallel_postulate
      let byBridge := cs.contains `Euclid.parallelPostulate_of_euclidPlane
      let byProj := pjs.contains (`Euclid.EuclidPlane, ppIdx)
      let usesProp := cs.contains `Euclid.ParallelPostulate
      if byConst || byBridge || byProj then touches := touches.push n
      else if usesProp then hyp := hyp.push n
      else neutral := neutral.push n
      -- continuity fields actually reached
      let used := contFields.filterMap (fun f =>
        let fn := `Euclid.ContinuityPlane ++ f
        if cs.contains fn then some f else none)
      if used.size > 0 then contUse := contUse.push (n, used)
  logInfo m!"=== {modName}: {total} declarations ===\n\nTOUCHES Axiom 5 in proof term ({touches.size}):\n{touches.toList}\n\nExplicit ParallelPostulate hypothesis ({hyp.size}):\n{hyp.toList}\n\nNEUTRAL ({neutral.size}):\n{neutral.toList}"

open Elab Command in
elab "#contsweep " modId:ident : command => do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modId.getId | throwError "no module"
  let contFields := getStructureFields env `Euclid.ContinuityPlane
  let mut perField : Array (Name × Array Name) := contFields.map (fun f => (f, #[]))
  for (n, _) in env.constants.toList do
    if env.getModuleIdxFor? n == some modIdx && !n.isInternal then
      if (n.toString.splitOn "._").length > 1 then continue
      let (cs, _) := transDeps env n
      perField := perField.map (fun (f, arr) =>
        if cs.contains (`Euclid.ContinuityPlane ++ f) then (f, arr.push n) else (f, arr))
  let msg := perField.map (fun (f, arr) => m!"  {f}: {arr.size} consumers in {modId.getId}")
  logInfo m!"ContinuityPlane field consumption in {modId.getId}:\n{MessageData.joinSep msg.toList "\n"}"

#sweep Euclid.Angles
#sweep Euclid.Pythagoras

#contsweep Euclid.Order
#contsweep Euclid.Basic
#contsweep Euclid.Triangles
#contsweep Euclid.Area
#contsweep Euclid.Angles
#contsweep Euclid.Pythagoras

