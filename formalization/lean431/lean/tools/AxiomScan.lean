import Lean
import Euclid

/-!
# AUDIT TOOL — `#axiomsweep` — regenerate `#print axioms` over every declaration of a module

Not part of the build (see `lean/tools/README.md`).  Run with:
`cd lean && lake build && lake env lean tools/AxiomScan.lean`

**GOTCHA (Lean v4.31):** `ConstantInfo.value?` SILENTLY DROPS THEOREM BODIES.  `valOf` below
matches `.thmInfo` explicitly for that reason; without it the computed closure is types-only and
every answer comes back falsely clean.  Preserve that if you adapt this file.
-/

/-!
AUDIT TOOL: regenerate `#print axioms` INDEPENDENTLY for **every** declaration
originating in `Euclid.Angles` and `Euclid.Pythagoras` (not only the ones the files chose to
guard), and report anything that is not a subset of Lean's own three.
-/

open Lean Elab Command

elab "#axiomsweep " modId:ident : command => do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modId.getId | throwError "no module"
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut bad : Array (Name × List Name) := #[]
  let mut n := 0
  let mut noneCnt := 0
  let mut propextOnly := 0
  let mut allThree := 0
  let mut other : Array (Name × List Name) := #[]
  for (c, _) in env.constants.toList do
    if env.getModuleIdxFor? c == some modIdx && !c.isInternal then
      if (c.toString.splitOn "._").length > 1 then continue
      n := n + 1
      let ax ← liftCoreM <| collectAxioms c
      let l := ax.toList
      if l.isEmpty then noneCnt := noneCnt + 1
      else if l == [`propext] then propextOnly := propextOnly + 1
      else if l.length == 3 then allThree := allThree + 1
      else other := other.push (c, l)
      for a in l do
        if !allowed.contains a then bad := bad.push (c, l)
  logInfo m!"=== {modId.getId}: {n} declarations ===\n  no axioms          : {noneCnt}\n  [propext] only     : {propextOnly}\n  all three          : {allThree}\n  other combinations : {other.size} -> {other.toList}\n\n  *** DECLARATIONS DEPENDING ON ANYTHING BEYOND propext/Classical.choice/Quot.sound: {bad.size} ***\n  {bad.toList}"

#axiomsweep Euclid.Angles
#axiomsweep Euclid.Pythagoras
#axiomsweep Euclid.Area
#axiomsweep Euclid.Axioms
#axiomsweep Euclid.Triangles
#axiomsweep Euclid.Order
#axiomsweep Euclid.Basic
#axiomsweep Euclid.Model
#axiomsweep Euclid.Prelude
