import LinearStochastic.UsualVersionFiltration
import Papers.arxiv_2610_14975.LinearStochastic.UsualVersionFiltration
import Lean

/-!
Type-directed bridges between the actual source and candidate theorems.
The lifted terms use only their arbitrary input proof and the standard
instances. The two source theorems do not provide a proof in either direction.
-/
open Lean Meta Elab Command MeasureTheory

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (μ.toProbabilityMeasure : Measure Ω) = μ := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    (P : Measure Ω).toProbabilityMeasure = P := rfl

private def verifyAt (expected : Expr) (term : Syntax) : TermElabM Unit := do
  let e ← Elab.Term.elabTermEnsuringType term expected
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars e
  let env ← getEnv
  unless (Kernel.check env {} expected).isOk do throwError "ill-formed target"
  let ok := (Kernel.check env {} value).bind fun t => Kernel.isDefEq env {} t expected
  unless ok.toOption == some true do throwError "closed bridge failed kernel validation"

run_cmd liftTermElabM do
  let a ← getConstInfo `LinearStochastic.UsualVersionFiltration.repaired_usual_eq
  let b ← getConstInfo `Papers.arxiv_2610_14975.LinearStochastic.UsualVersionFiltration.repaired_usual_eq
  let right := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
  verifyAt (← mkArrow a.type right) (← `(
    fun h {Ω ι} [m : MeasurableSpace Ω] [Finite ι] {P : ProbabilityMeasure Ω}
        [c : (P : Measure Ω).IsComplete] {W} hm hw =>
      @h Ω ι m (Fintype.ofFinite ι) (P : Measure Ω) inferInstance c W hm hw))
  verifyAt (← mkArrow right a.type) (← `(
    fun h {Ω ι} [m : MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
        [c : μ.IsComplete] {W} hm hw =>
      @h Ω ι m (Finite.of_fintype ι) μ.toProbabilityMeasure c W hm hw))
  logInfo "repaired_usual_eq: original → packaged and packaged → original types kernel-checked"
