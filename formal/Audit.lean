import Lean
import PriceOfLearning
import ImpactAbsorption

/-!
Lists the axioms behind every theorem and lemma of the two libraries.
Run with `lake env lean Audit.lean` after `lake build`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut bad : Nat := 0
  for lib in [`PriceOfLearning, `ImpactAbsorption] do
    let mut libCount : Nat := 0
    for h : i in [0:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[i]
      if modName.getRoot != lib then continue
      let mut n : Nat := 0
      let mut lines : Array String := #[]
      for c in env.header.moduleData[i]!.constNames do
        match env.find? c with
        | some (ConstantInfo.axiomInfo _) =>
            bad := bad + 1
            lines := lines.push s!"AXIOM DECLARED {c}"
        | some (ConstantInfo.thmInfo _) =>
            n := n + 1
            let ax ← liftCoreM (collectAxioms c)
            let names := (ax.map toString).qsort (· < ·)
            lines := lines.push s!"{c}: {names.toList}"
            if ax.any (fun a => !allowed.contains a) then
              bad := bad + 1
              lines := lines.push s!"NONSTANDARD {c}"
        | _ => pure ()
      IO.println s!"MODULE {modName} theorems={n}"
      for l in lines.qsort (· < ·) do IO.println s!"  {l}"
      libCount := libCount + n
    IO.println s!"LIBRARY {lib} theorems={libCount}"
    total := total + libCount
  IO.println s!"TOTAL theorems={total} violations={bad}"
  if bad != 0 then throwError "non-standard axioms found"
