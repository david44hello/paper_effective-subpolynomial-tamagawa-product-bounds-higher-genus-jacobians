/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A Wigert bound for products over finite places of a number field

The single comparison is the numerical estimate in Proposition 4.1, Step 2.
For a field of degree at most D, take any finite set S of finite places,
possibly empty. Write N(v) for the absolute norm of the corresponding prime
ideal. The numbers g, D, t(v) and c(v) are natural numbers, and t(v) may be
zero. For real B ≥ 1 and M ≥ 3, the inputs are

* ∑ over S of (1 + t(v)) log N(v) ≤ M,
* 0 < c(v) ≤ B max(1, t(v))^g on S.

With C = (2 + D/9) log B + 2g + gD (1 + log(1/log 2)/9), the conclusion
is log (∏ over S of c(v)) ≤ C M / log M + exp(9) C / 9.

The paper supplies the geometric inputs for Jacobians. The other library
results, including the local index and subdivision count, are outside
this comparison. The isolated conditional companion is independent of it. -/

@[expose] public section
noncomputable section
open Real NumberField Module
namespace Tamagawa

/-- The weighted norm budget and pointwise polynomial bound imply an explicit
bound for the product of the local factors. All logarithms are natural. -/
theorem wigert_prime_norm_bound.{u} {K : Type u} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (t c : FinitePlace K → ℕ) (g D : ℕ)
    (hD : Module.finrank ℚ K ≤ D) (B M : ℝ) (hB : 1 ≤ B) (hM : 3 ≤ M)
    (budget : ∑ v ∈ S, (1+(t v : ℝ))*log (v.maximalIdeal.asIdeal.absNorm : ℝ) ≤ M)
    (hc : ∀ v ∈ S, 0 < c v ∧ (c v : ℝ) ≤ B*(max 1 (t v : ℝ))^g) :
    let C := (2+(D:ℝ)/9)*log B + 2*g + g*D*(1+log (1/log 2)/9)
    log ((∏ v ∈ S, c v : ℕ) : ℝ) ≤ C * (M/log M) + exp 9 / 9 * C := by
  sorry
end Tamagawa
