import LinearStochastic.JointUsualBrownianGlobal
import Papers.arxiv_2610_14975.LinearStochastic.JointUsualBrownianGlobal
import Lean

/-!
Type-directed bridges between the actual source and candidate theorems.
The lifted terms use only their arbitrary input proof and the standard
instances. The two source theorems do not provide a proof in either direction.
-/
open Lean Meta Elab Command MeasureTheory

private def verifyAt (expected : Expr) (term : Syntax) : TermElabM Unit := do
  let e ← Elab.Term.elabTermEnsuringType term expected
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars e
  let env ← getEnv
  unless (Kernel.check env {} expected).isOk do throwError "ill-formed target"
  let ok := (Kernel.check env {} value).bind fun t => Kernel.isDefEq env {} t expected
  unless ok.toOption == some true do throwError "closed bridge failed kernel validation"

run_cmd liftTermElabM do
  let a ← getConstInfo `LinearStochastic.JointUsualBrownianGlobal.coordinateForward
  let b ← getConstInfo `Papers.arxiv_2610_14975.LinearStochastic.JointUsualBrownianGlobal.coordinateForward
  let right := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
  verifyAt (← mkArrow a.type right) (← `(
    fun h {Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [hp : IsProbabilityMeasure μ]
        [hc : μ.IsComplete] {ι} {W} hw hm hind [Finite ι] i =>
      let hold := @h Ω m μ hp hc ι (Fintype.ofFinite ι) W hw hm hind i
      ⟨hold.adapted, hold.indep⟩))
  verifyAt (← mkArrow right a.type) (← `(
    fun h {Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [hp : IsProbabilityMeasure μ]
        [hc : μ.IsComplete] {ι} [Fintype ι] {W} hw hm hind i =>
      let hnew := @h Ω m μ hp hc ι W hw hm hind (Finite.of_fintype ι) i
      ⟨hnew.adapted, hnew.indep⟩))
  logInfo "coordinateForward: both type transports and both fields of independence kernel-checked"
