import SOS
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Lean Elab Command Term Meta
set_option maxHeartbeats 220000
set_option maxRecDepth 4096
set_option linter.all false

-- One command per closed proposition. A failed search never declares a theorem.
elab "pilot " idx:num mode:num " : " statement:term : command => do
  liftTermElabM do
    let output ← IO.FS.Handle.mk "/dev/stdout" .write
    output.putStrLn s!"START {idx.getNat}"
    output.flush
    let p ← instantiateMVars (← elabType statement)
    synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    if p.hasMVar || ! (← isProp p) then throwError "invalid statement"
    let tac ← if mode.getNat == 1 then
        `(tactic| (intros; sos))
      else
        `(tactic| (intros; repeat' apply And.intro
                   all_goals
                     first
                     | assumption
                     | positivity
                     | ring1
                     | (field_simp <;> ring1)
                     | sos
                     | (field_simp <;> sos)
                     | nlinarith))
    let g ← mkFreshExprMVar p
    let t ← IO.monoNanosNow
    try
      let rest ← Tactic.run g.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
      let proof ← instantiateMVars g
      if !rest.isEmpty || proof.hasMVar || proof.hasSorry || proof.hasFVar then
        throwError "incomplete"
      let s ← IO.monoNanosNow
      let env ← getEnv
      let .ok ty := Lean.Kernel.check env {} proof | throwError "kernel rejected proof"
      unless Lean.Kernel.isDefEqGuarded env {} ty p do throwError "wrong type"
      let v ← IO.monoNanosNow
      output.putStrLn s!"RESULT {idx.getNat} proved {s-t} {v-s}"
      output.flush
    catch ex =>
      let v ← IO.monoNanosNow
      let reason := match ex with | .internal .. => "budget" | _ => "unknown"
      output.putStrLn s!"RESULT {idx.getNat} {reason} {v-t} 0"
      output.flush
