/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Tamagawa.Wigert
public import Mathlib.Computability.Partrec
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # UNREFEREED arithmetic BMY input, Theorem 2.1

The interpretation supplies the genus and minimal local node counts for the
curve, the stable-model predicate, and the total geometric thickness at each
prime of the extension. This interface records the thickness clause used here.
-/
@[expose] public section
noncomputable section
open NumberField Real Module
namespace Tamagawa.Companion
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

def radicalLog (S : Finset (FinitePlace K)) : ℝ :=
  ∑ v ∈ S, log (v.maximalIdeal.asIdeal.absNorm : ℝ)

def delta (nodeMass : FinitePlace E → ℕ) : ℝ :=
  (∑ᶠ w, (nodeMass w : ℝ) * log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / finrank K E

/-- The published announcement is a named input for a family of curves and
models interpreted over K and E. The constant function carries its computability
witness. Only the stable thickness conclusion and finite bad support are used. -/
def ArithmeticBMYInput {X : Type*} (genus : X → ℕ) (stable : X → Prop)
    (nu : X → FinitePlace K → ℕ∞) (mass : X → FinitePlace E → ℕ)
    (A : ℕ × ℕ × ℕ → ℕ) : Prop :=
  Computable A ∧ ∀ (x : X) (D n : ℕ) (ε : ℝ), 2 ≤ genus x → finrank ℚ K ≤ D →
    1/((n:ℝ)+1) ≤ ε → stable x →
    {v | nu x v ≠ 0}.Finite ∧ ∀ S : Finset (FinitePlace K), (∀ v, v ∈ S ↔ nu x v ≠ 0) →
      delta (K := K) (mass x) ≤ (4*(genus x:ℝ)+2+ε) *
      (log |(discr K : ℝ)| + radicalLog S) + A (genus x,D,n)

private theorem ratio_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) : x/log x ≤ y/log y := by
  have xp : 0 < x := by linarith
  have yp := xp.trans_le hxy
  have lx : 1 ≤ log x := (le_log_iff_exp_le xp).mpr (by linarith [exp_one_lt_d9])
  have ly := log_le_log xp hxy
  have h := log_le_sub_one_of_pos (div_pos yp xp)
  rw [log_div yp.ne' xp.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h xp.le
  simp only [mul_sub,show x*(y/x) = y by field_simp,mul_one] at hh
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr lx)]

/-- Conditional passage from the stable thickness estimate to the printed
Wigert constants. T bounds the extension degree; transfer and local component
estimates are explicit geometric data in this statement. -/
theorem product_from_bmy {X : Type*} (genus : X → ℕ) (stable : X → Prop)
    (nu : X → FinitePlace K → ℕ∞) (mass : X → FinitePlace E → ℕ)
    (A : ℕ × ℕ × ℕ → ℕ) (input : ArithmeticBMYInput genus stable nu mass A)
    (x : X) (D T : ℕ) (hg : 2 ≤ genus x) (hD : finrank ℚ K ≤ D) (hs : stable x)
    (S : Finset (FinitePlace K)) (hS : ∀ v, v ∈ S ↔ nu x v ≠ 0)
    (t c : FinitePlace K → ℕ) (B : ℝ) (hB : 1 ≤ B)
    (transfer : ∑ v ∈ S, (t v : ℝ)*log (v.maximalIdeal.asIdeal.absNorm : ℝ) ≤ T*delta (K := K) (mass x))
    (localBound : ∀ v ∈ S, 0 < c v ∧ (c v : ℝ) ≤ B*(max 1 (t v : ℝ))^(genus x)) :
    let g : ℝ := genus x
    let L := 3+log |(discr K : ℝ)| + radicalLog S
    let C := (2+(D:ℝ)/9)*log B + 2*g + g*D*(1+log (1/log 2)/9)
    log ((∏ v ∈ S, c v : ℕ) : ℝ) ≤ ((T*(4*g+3)+1)*C)*(L/log L) +
      C*(T*(A (genus x,D,0) : ℝ)/log 3 + exp 9/9) := by
  let g : ℝ := genus x
  let a : ℝ := A (genus x,D,0)
  let M := 3+radicalLog S + T*delta (K := K) (mass x)
  let L := 3+log |(discr K : ℝ)| + radicalLog S
  let k := (T:ℝ)*(4*g+3)+1
  let U := k*L+T*a
  let C := (2+(D:ℝ)/9)*log B + 2*g + g*D*(1+log (1/log 2)/9)
  have lip (v : FinitePlace K) : 0 ≤ log (v.maximalIdeal.asIdeal.absNorm : ℝ) :=
    log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))
  have rad : 0 ≤ radicalLog S := Finset.sum_nonneg fun v _ => lip v
  have disc : 0 ≤ log |(discr K : ℝ)| := log_nonneg (by
    exact_mod_cast (Int.one_le_abs (NumberField.discr_ne_zero K)))
  have masspos : 0 ≤ (T:ℝ)*delta (K := K) (mass x) := (Finset.sum_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg _) (lip v)).trans transfer
  have hM : 3 ≤ M := by dsimp [M]; linarith
  have hL : 3 ≤ L := by dsimp [L]; linarith
  have hw := wigert_prime_norm_bound S t c (genus x) D hD B M hB hM (by
    simp_rw [add_mul,one_mul,Finset.sum_add_distrib]
    change radicalLog S + _ ≤ _
    dsimp [M]; linarith) localBound
  have hd := (input.2 x D 0 1 hg hD (by norm_num) hs).2 S hS
  have hMU : M ≤ U := by
    dsimp [M,U,k,L,g,a]
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg T : (0:ℝ) ≤ T),
      Nat.cast_nonneg T (α := ℝ),Nat.cast_nonneg (genus x) (α := ℝ)]
  have hk : 1 ≤ k := by
    dsimp [k,g]
    have hp : 0 ≤ (T:ℝ)*(4*(genus x:ℝ)+3) := by positivity
    linarith
  have hLU : L ≤ U := by
    dsimp [U]
    nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (show 0 ≤ L by linarith),
      mul_nonneg (Nat.cast_nonneg T (α := ℝ)) (Nat.cast_nonneg (A (genus x,D,0)) (α := ℝ))]
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  have h3L := log_le_log (by norm_num) hL
  have hLL := log_le_log (by linarith) hLU
  have hratio : M/log M ≤ k*(L/log L) + T*a/log 3 := (ratio_le hM hMU).trans (by
    change (k*L+T*a)/log U ≤ _
    rw [add_div,mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by linarith) (by linarith) hLL) (by linarith))
      (div_le_div_of_nonneg_left (by dsimp [a]; positivity) h3 (h3L.trans hLL)))
  have ha : 0 ≤ log (1/log 2) := log_nonneg ((one_le_div (log_pos (by norm_num : (1:ℝ)<2))).mpr (by linarith [log_two_lt_d9]))
  have hC : 0 ≤ C := by dsimp [C,g]; have := log_nonneg hB; positivity
  change log _ ≤ (k*C)*(L/log L) + C*(T*a/log 3+exp 9/9)
  change log _ ≤ C*(M/log M) + exp 9/9*C at hw
  exact hw.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hratio hC) _).trans_eq (by ring))
end Tamagawa.Companion
