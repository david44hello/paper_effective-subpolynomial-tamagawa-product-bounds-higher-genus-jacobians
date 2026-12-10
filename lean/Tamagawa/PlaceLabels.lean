/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Explicit count of finite-place sets of bounded logarithmic norm -/

@[expose] public section
noncomputable section
namespace Tamagawa
open NumberField Module Ideal IsDedekindDomain Finset

theorem place_labels (K : Type*) [Field K] [NumberField K] :
    ∃ label : FinitePlace K → Nat.Primes × Fin (finrank ℚ K), Function.Injective label ∧
      ∀ v, (label v).1.val ≤ v.maximalIdeal.asIdeal.absNorm := by
  classical
  let P (w : FinitePlace K) := w.maximalIdeal.asIdeal
  let under (w : FinitePlace K) : Nat.Primes := ⟨((P w).under ℤ).absNorm, by
    let : (P w).IsPrime := w.maximalIdeal.isPrime
    let : NeZero (P w) := ⟨w.maximalIdeal.ne_bot⟩
    exact Nat.absNorm_under_prime (P w)⟩
  let base (p : Nat.Primes) := Ideal.span ({(p.val : ℤ)} : Set ℤ)
  have nz (p : Nat.Primes) : base p ≠ ⊥ := by simp [base,p.property.ne_zero]
  let basePrime (p : Nat.Primes) : (base p).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast p.property.ne_zero)).mpr (Nat.prime_iff_prime_int.mp p.property)
  let baseMax (p : Nat.Primes) : (base p).IsMaximal := (basePrime p).isMaximal (nz p)
  let above (p : Nat.Primes) := IsDedekindDomain.primesOverFinset (base p) (𝓞 K)
  have count (p : Nat.Primes) : (above p).card ≤ finrank ℚ K := by
    let T := (base p).primesOver (𝓞 K)
    have eq : (above p).card = Fintype.card T := by
      change ((IsDedekindDomain.primesOverFinset (base p) (𝓞 K))).card = _
      have hset : ((above p : Finset _) : Set _) = T := by
        ext P
        exact IsDedekindDomain.mem_primesOverFinset_iff (nz p) _
      exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (Equiv.cast (congrArg (fun s : Set (Ideal (𝓞 K)) => ↥s) hset)))
    rw [eq, ← RingOfIntegers.rank K, ← Ideal.sum_ramification_inertia_eq_finrank (base p) (𝓞 K),
      Fintype.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P _ => by
      have : P.val.IsPrime := P.property.1
      exact Nat.mul_pos (P.val.ramificationIdx_pos ℤ) (P.val.inertiaDeg_pos ℤ)
  have mem (v : FinitePlace K) : P v ∈ above (under v) :=
    (IsDedekindDomain.mem_primesOverFinset_iff (nz (under v)) _).mpr ⟨v.maximalIdeal.isPrime,Int.liesOver_span_absNorm _⟩
  let slot (p : Nat.Primes) (I : Ideal (𝓞 K)) : ℕ :=
    if h : I ∈ above p then (Fintype.equivFin (above p) ⟨I,h⟩).val else 0
  have small (v : FinitePlace K) : slot (under v) (P v) < finrank ℚ K := by
    simp only [slot,dite_eq_left (mem v)]
    exact lt_of_lt_of_le (Fin.isLt _) (by simpa using count (under v))
  let label (v : FinitePlace K) : Nat.Primes × Fin (finrank ℚ K) := (under v,⟨_,small v⟩)
  refine ⟨label,?_,fun w => Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot)) (Int.absNorm_under_dvd_absNorm (P w))⟩
  · intro x y h
    have hp : under x=under y := congrArg Prod.fst h
    have hi : slot (under x) (P x)=slot (under y) (P y) := congrArg (fun q : Nat.Primes × Fin (finrank ℚ K) => q.2.val) h
    have hy : P y ∈ above (under x) := hp ▸ mem y
    rw [← hp] at hi
    simp only [slot,dite_eq_left (mem x),dite_eq_left hy] at hi
    have eq := (Fintype.equivFin (above (under x))).injective (Fin.ext hi)
    exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr (congrArg Subtype.val eq))

end Tamagawa
