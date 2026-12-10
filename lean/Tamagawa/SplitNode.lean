/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Henselian
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Tamagawa
open PowerSeries

/-- The formal square-root and split-node calculation in Theorem 1.3. It holds
over a ring in which 2 and the chosen square root of the constant term are units.
The identity of equations is valid after every algebra map out of the series ring. -/
theorem split_node_equation.{u,v} {R : Type u} [CommRing R] (two : Rˣ) (htwo : (two : R) = 2)
    (h : R⟦X⟧) (a : Rˣ) (h0 : constantCoeff h = (a : R)^2) (M : R) :
    ∃ u : R⟦X⟧ˣ, (u : R⟦X⟧)^2 = h ∧ constantCoeff (u : R⟦X⟧) = a ∧
      ∀ (S : Type v) [CommRing S] (φ : R⟦X⟧ →+* S) (y : S),
        let x := φ X
        let b := φ (C M)
        let half := φ (C (↑two⁻¹ : R))
        let z := x-b*half
        let w := y*φ (↑u⁻¹ : R⟦X⟧)
        y^2 = x*(x-b)*φ h ↔ (z-w)*(z+w) = (b*half)^2 := by
  classical
  let I : Ideal R⟦X⟧ := Ideal.span {X}
  let f : Polynomial R⟦X⟧ := Polynomial.X^2 - Polynomial.C h
  let a₀ : R⟦X⟧ := C (a : R)
  have monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have init : f.eval a₀ ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [f,a₀,h0]
  have deriv : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)) := by
    have h2 : IsUnit (2 : R⟦X⟧) := by
      have hh := two.isUnit.map (C : R →+* R⟦X⟧)
      rw [htwo, show (2:R)=1+1 by norm_num,map_add,map_one] at hh
      simpa only [one_add_one_eq_two] using hh
    have hunit := h2.mul (a.isUnit.map (C : R →+* R⟦X⟧))
    simpa [f,a₀,Polynomial.derivative_X_pow,show (2:R⟦X⟧)=1+1 by norm_num] using hunit.map (Ideal.Quotient.mk I)
  obtain ⟨s, root, cong⟩ := HenselianRing.is_henselian (I := I) f monic a₀ init deriv
  rw [Ideal.mem_span_singleton, X_dvd_iff] at cong
  have hs0 : constantCoeff s = a := by simpa [a₀,sub_eq_zero] using cong
  have hu : IsUnit s := isUnit_iff_constantCoeff.mpr (hs0 ▸ a.isUnit)
  have hh : s^2 = h := by simpa [Polynomial.IsRoot,f,sub_eq_zero] using root
  refine ⟨hu.unit,by simpa only [IsUnit.unit_spec] using hh,by simpa only [IsUnit.unit_spec] using hs0,?_⟩
  intro S _ φ y
  dsimp only
  let b := φ (C M)
  let x := φ X
  let j := φ (C (↑two⁻¹ : R))
  let v := φ (hu.unit : R⟦X⟧)
  let iv := φ (↑hu.unit⁻¹ : R⟦X⟧)
  have hhalf : 2*j = 1 := by
    have ht := congrArg (fun t : R => φ (C t)) two.mul_inv
    simp only [htwo,show (2:R)=1+1 by norm_num,map_mul,map_add,map_one] at ht
    simpa only [one_add_one_eq_two,j] using ht
  have hvi : v*iv = 1 := by
    change φ (hu.unit : R⟦X⟧) * φ (↑hu.unit⁻¹ : R⟦X⟧) = _
    rw [← map_mul, hu.unit.mul_inv, map_one]
  have hs : φ h = v^2 := by
    rw [← hh,map_pow]; simp [v]
  change y^2 = x*(x-b)*φ h ↔ (x-b*j-y*iv)*(x-b*j+y*iv) = (b*j)^2
  rw [hs]
  constructor
  · intro he
    linear_combination -(iv^2)*he - x*b*hhalf - x*(x-b)*(v*iv+1)*hvi
  · intro he
    linear_combination -(v^2)*he - x*b*v^2*hhalf - y^2*(v*iv+1)*hvi

/-- At a prime bigger than all the positive indices the explicit hyperelliptic
factor in Theorem 1.3 has a unit square root with the prescribed factorial
constant term in the integral p-adic power series ring. -/
theorem hyperelliptic_unit_root (p n : ℕ) [Fact p.Prime] (hp : 2 < p) (hn : n < p) :
    let h : ℤ_[p]⟦X⟧ := ∏ i ∈ Finset.range n, (X + C (((i+1 : ℕ) : ℤ_[p])^2))
    ∃ u : ℤ_[p]⟦X⟧ˣ, (u : ℤ_[p]⟦X⟧)^2 = h ∧ constantCoeff (u : ℤ_[p]⟦X⟧) = (n.factorial : ℤ_[p]) := by
  let h : ℤ_[p]⟦X⟧ := ∏ i ∈ Finset.range n, (X + C (((i+1 : ℕ) : ℤ_[p])^2))
  have htwo : IsUnit (2 : ℤ_[p]) := by
    change IsUnit ((2:ℕ):ℤ_[p])
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hfac : IsUnit (n.factorial : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr fun h => hn.not_ge
      ((Fact.out : Nat.Prime p).dvd_factorial.mp h)
  have eq : constantCoeff h = ((n.factorial:ℤ_[p]))^2 := by
    simp only [h, map_prod,map_add,constantCoeff_X,constantCoeff_C,zero_add, Finset.prod_pow]
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  obtain ⟨u,hu,ha,_⟩ := split_node_equation.{0,0} htwo.unit htwo.unit_spec h hfac.unit
    (by simpa only [IsUnit.unit_spec] using eq) 0
  exact ⟨u,hu,ha.trans hfac.unit_spec⟩
end Tamagawa
