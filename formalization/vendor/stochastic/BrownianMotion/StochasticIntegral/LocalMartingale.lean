/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

/- Compatibility modifications for Lean 4.35.0-rc2 by Yu Wang and contributors,
2026-10-17. See vendor/stochastic/provenance.json and compatibility.patch. -/

public import BrownianMotion.StochasticIntegral.LocalMartingaleCore
public import BrownianMotion.Auxiliary.IsStoppingTime
public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.Locally
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-! Additional upstream results, including unfinished statements from the vendored revision.
The paper imports the proved results in the corresponding Core module. -/

@[expose] public section

open MeasureTheory Filter TopologicalSpace Function
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
variable [SecondCountableTopology ι]
variable [PseudoMetrizableSpace ι]
variable [IsFiniteMeasure P] [Approximable 𝓕 P]

/-- Càdlàg submartingales are a stable class. -/
lemma isStable_submartingale [LE E] :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ Submartingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) := by
  sorry

end ProbabilityTheory
