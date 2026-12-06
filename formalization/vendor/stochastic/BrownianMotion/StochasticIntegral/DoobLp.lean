/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/
module

/- Compatibility modifications for Lean 4.35.0-rc2 by Yu Wang and contributors,
2026-10-17. See vendor/stochastic/provenance.json and compatibility.patch. -/

public import BrownianMotion.StochasticIntegral.DoobLpCore
public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.Cadlag
public import Mathlib.Probability.Martingale.OptionalStopping

/-! Additional upstream results, including unfinished statements from the vendored revision.
The paper imports the proved results in the corresponding Core module. -/

@[expose] public section

open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]
variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

theorem integral_iSup_le_norm_rpow_le (hmar : Martingale X 𝓕 P) (T : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ∫⁻ ω, ‖X T ω‖ₑ ^ p ∂P := by
  sorry

theorem integral_iSup_norm_rpow_le (hmar : Martingale X 𝓕 P)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P := by
  sorry

end ProbabilityTheory
