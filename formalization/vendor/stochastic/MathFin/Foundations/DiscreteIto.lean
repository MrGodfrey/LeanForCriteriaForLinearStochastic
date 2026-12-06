/-
Copyright (c) 2026 Yu Wang and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Second-order increments along a finite path -/

public section

namespace MathFin

/-- The residual after subtracting the linear and quadratic increments at the left endpoint. -/
@[expose] noncomputable def discreteTaylorRemainder
    (f f' f'' : ℝ → ℝ) (Xk Xkp1 : ℝ) : ℝ :=
  f Xkp1 - f Xk - f' Xk * (Xkp1 - Xk) - (1 / 2) * (f'' Xk * (Xkp1 - Xk) ^ 2)

/-- Summing the increments and their residuals gives the change between endpoints. -/
theorem discrete_ito_formula
    (N : ℕ) (X : ℕ → ℝ) (f f' f'' : ℝ → ℝ) :
    f (X N) - f (X 0) =
      (∑ k ∈ Finset.range N, f' (X k) * (X (k + 1) - X k)) +
      (1 / 2) *
        (∑ k ∈ Finset.range N, f'' (X k) * (X (k + 1) - X k) ^ 2) +
      ∑ k ∈ Finset.range N,
        discreteTaylorRemainder f f' f'' (X k) (X (k + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    simp only [discreteTaylorRemainder] at ih ⊢
    linear_combination ih

end MathFin
