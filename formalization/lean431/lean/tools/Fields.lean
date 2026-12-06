import Lean
import Euclid

/-!
# AUDIT TOOL — `#axfields` — which axiom-base fields a declaration actually consumes

Not part of the build (see `lean/tools/README.md`).  Run with:
`cd lean && lake build && lake env lean tools/Fields.lean`

**GOTCHA (Lean v4.31):** `ConstantInfo.value?` SILENTLY DROPS THEOREM BODIES.  `valOf` below
matches `.thmInfo` explicitly for that reason; without it the computed closure is types-only and
every answer comes back falsely clean.  Preserve that if you adapt this file.
-/

open Lean Elab Command
def valOf : ConstantInfo → Option Expr
  | .thmInfo v => some v.value | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value | _ => none
partial def collectExpr (e : Expr) (acc : Std.HashSet Name) : Std.HashSet Name :=
  match e with
  | Expr.const n _ => acc.insert n
  | Expr.app f a => collectExpr a (collectExpr f acc)
  | Expr.lam _ t b _ => collectExpr b (collectExpr t acc)
  | Expr.forallE _ t b _ => collectExpr b (collectExpr t acc)
  | Expr.letE _ t v b _ => collectExpr b (collectExpr v (collectExpr t acc))
  | Expr.mdata _ b => collectExpr b acc
  | Expr.proj _ _ b => collectExpr b acc
  | _ => acc
partial def transDeps (env : Environment) (start : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut acc : Std.HashSet Name := {}
  let mut todo : Array Name := #[start]
  while todo.size > 0 do
    let n := todo.back!; todo := todo.pop
    if !seen.contains n then
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        acc := collectExpr ci.type acc
        acc := match valOf ci with | some v => collectExpr v acc | none => acc
        for c in acc do if !seen.contains c then todo := todo.push c
  return acc
/-- Which AXIOM-BASE FIELDS does a declaration actually consume? -/
elab "#axfields " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload id
  let env ← getEnv
  let cs := transDeps env n
  let classes : List Name := [`Euclid.NeutralPlane, `Euclid.OrderedPlane, `Euclid.EuclidPlane,
                              `Euclid.CongruencePlane, `Euclid.ContinuityPlane,
                              `Euclid.EuclidAreaPlane, `Euclid.FigurePlane]
  let mut out : Array MessageData := #[]
  for c in classes do
    let fs := getStructureFields env c
    let used := fs.filter (fun f => cs.contains (c ++ f))
    if used.size > 0 then out := out.push m!"  {c}: {used.toList}"
  logInfo m!"{n} consumes:\n{MessageData.joinSep out.toList "\n"}"

#axfields Euclid.ray_trichotomy
#axfields Euclid.exterior_angle_greater
#axfields Euclid.thales
#axfields Euclid.angle_transfer_unique
#axfields Euclid.playfair_parallel_postulate_existence
#axfields Euclid.playfair_parallel_postulate
