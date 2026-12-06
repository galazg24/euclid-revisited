import Elements
import Elements.BookII
import Lean
open Lean Meta Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PortAudit
private def arr (xs : List Json) : Json := .arr xs.toArray
private def str (s : String) : Json := .str s
private def nat (n : Nat) : Json := toJson n
private def nm (n : Name) : Json := str n.toString
private def bi (b : BinderInfo) : String := match b with
 | .default => "explicit" | .implicit => "implicit" | .strictImplicit => "strictImplicit" | .instImplicit => "instance"
private partial def lvl (ps : List Name) : Level → Json
 | .zero => arr [str "zero"]
 | .succ a => arr [str "succ", lvl ps a]
 | .max a b => arr [str "max", lvl ps a, lvl ps b]
 | .imax a b => arr [str "imax", lvl ps a, lvl ps b]
 | .param n => arr [str "param", nat (ps.idxOf n)]
 | .mvar n => arr [str "UNRESOLVED_LEVEL", nm n.name]
private partial def expr (ps : List Name) : Expr → Json
 | .bvar n => arr [str "bvar",nat n]
 | .fvar n => arr [str "UNRESOLVED_FVAR",nm n.name]
 | .mvar n => arr [str "UNRESOLVED_MVAR",nm n.name]
 | .sort l => arr [str "sort",lvl ps l]
 | .const n ls => arr [str "const",nm n,arr (ls.map (lvl ps))]
 | .app f a => arr [str "app",expr ps f,expr ps a]
 | .lam _ t b i => arr [str "lambda",str (bi i),expr ps t,expr ps b]
 | .forallE _ t b i => arr [str "forall",str (bi i),expr ps t,expr ps b]
 | .letE _ t v b nd => arr [str "let",toJson nd,expr ps t,expr ps v,expr ps b]
 | .lit (.natVal n) => arr [str "nat",nat n]
 | .lit (.strVal s) => arr [str "string",str s]
 | .mdata _ b => expr ps b
 | .proj n i b => arr [str "proj",nm n,nat i,expr ps b]
private def kind : ConstantInfo → String
 | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
 | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
 | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"
private def names (ns : Array Name) : Json := toJson (ns.map toString)
private def modName (env : Environment) (n : Name) : Name :=
 match env.getModuleIdxFor? n with | some i => env.header.moduleNames[i.toNat]! | none => .anonymous
private def project (env : Environment) (n : Name) : Bool := (`Elements).isPrefixOf (modName env n)
private def math (env : Environment) (n : Name) : Bool := project env n && !(`Elements.Meta).isPrefixOf (modName env n)
private def info (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM Json := do
 let proof ← isProp ci.type
 let value := if proof then none else ci.value?
 let flags := ["instance", "class", "internal", "auxRec", "noConf", "matcher", "projection"].zip
   [isInstanceCore env n,isClass env n,n.isInternalDetail,isAuxRecursor env n,isNoConfusion env n,isMatcherCore env n,(env.getProjectionFnInfo? n).isSome]
 let ax ← collectAxioms n
 let ty ← withOptions (fun o => o.setBool `pp.all true |>.setBool `pp.universes true |>.setBool `pp.proofs true) (ppExpr ci.type)
 let mut fields := [("name",nm n),("module",nm (modName env n)),("kind",str (kind ci)),("universes",toJson (ci.levelParams.map toString)),
  ("type",expr ci.levelParams ci.type),("pretty_type",str (toString ty)),("is_proof",toJson proof),
  ("value",value.map (expr ci.levelParams) |>.getD .null),
  ("type_deps",names ci.type.getUsedConstants),
  ("value_deps",names (value.map Expr.getUsedConstants |>.getD #[])),
  ("proof_deps",names (if proof then (ci.value? true).map Expr.getUsedConstants |>.getD #[] else #[])),
  ("axioms",names ax),("flags",toJson (flags.filter (·.2) |>.map (·.1))),
  ("reducibility",str (reprStr (getReducibilityStatusCore env n))),
  ("unsafe",toJson ci.isUnsafe)]
 match ci with
 | .defnInfo d => fields := fields ++ [("hints",str (match d.hints with | .opaque => "opaque" | .abbrev => "abbrev" | .regular n => s!"regular {n}")),("safety",str (reprStr d.safety))]
 | .inductInfo d => fields := fields ++ [("constructors",names d.ctors.toArray),("numParams",nat d.numParams),("numIndices",nat d.numIndices),("mutual",names d.all.toArray),("isRec",toJson d.isRec)]
 | .ctorInfo d => fields := fields ++ [("induct",nm d.induct),("numParams",nat d.numParams),("numFields",nat d.numFields),("cidx",nat d.cidx)]
 | _ => pure ()
 return Json.mkObj fields
#eval show CommandElabM Unit from do
 let env ← getEnv
 let some out ← IO.getEnv "AUDIT_OUT" | throwError "AUDIT_OUT required"
 let h ← IO.FS.Handle.mk out .write
 let roots := env.constants.toList.filter (fun (n,_) => project env n) |>.map (·.1)
 let mut todo := roots.toArray
 let mut seen : NameSet := {}
 let mut count := 0
 while !todo.isEmpty do
  let n := todo.back!
  todo := todo.pop
  if seen.contains n then continue
  seen := seen.insert n
  let some ci := env.find? n | continue
  let row ← liftTermElabM (info env n ci)
  h.putStrLn row.compress
  count := count + 1
  -- Include transitive external vocabulary for mathematical declarations. Meta tool
  -- internals have their complete project records but do not seed external vocabulary.
  if !project env n || math env n then
   todo := todo ++ ci.type.getUsedConstants
   let proof ← liftTermElabM (isProp ci.type)
   if !proof then
    if let some v := ci.value? then todo := todo ++ v.getUsedConstants
   if let .inductInfo d := ci then todo := todo ++ d.ctors.toArray
 h.flush
 IO.println s!"exported {roots.length} project declarations and {count - roots.length} transitive external declarations"
end PortAudit
