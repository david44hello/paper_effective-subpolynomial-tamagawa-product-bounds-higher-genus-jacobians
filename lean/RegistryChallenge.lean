/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform local indices, series subdivision and prime-norm bounds

The three targets are the group-index core of the wild base-change estimate,
the exact matroid basis count under series subdivision, and the local-to-global
Wigert estimate over actual finite places. Geometry supplies the Néron component
maps, the dual graph and the local numerical data in the paper. -/
@[expose] public section
noncomputable section
open Set Matroid Real NumberField Module
namespace Tamagawa

/-- Replacing each edge by a series class: pull the dual matroid back along
the projection from individual segments to edges, then dualize. -/
def seriesExpansion {E : Type*} (M : Matroid E) (length : E → ℕ) :
    Matroid ((e : E) × Fin (length e)) := (M✶.comap Sigma.fst)✶

/-- Group-index core of the tame and wild base-change estimate. A finite-index
p-adic lattice gives the exact multiplication index. A quotient map and a
trace with composite multiplication by m then bound the component quotient. -/
theorem wild_component_index.{u,v,w} {A : Type u} [AddCommGroup A]
    {Φ : Type v} [AddCommGroup Φ] [Finite Φ] {Ψ : Type w} [AddCommGroup Ψ] [Finite Ψ]
    (U : AddSubgroup A) [U.FiniteIndex] (p d m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (lattice : U ≃+ (Fin d → ℤ_[p])) (q : A →+ Φ) (hq : Function.Surjective q)
    (α : Φ →+ Ψ) (β : Ψ →+ Φ) (trace : ∀ x, β (α x) = m • x) :
    let μ := nsmulAddMonoidHom (α := A) m
    μ.range.index = Nat.card μ.ker * (p ^ padicValNat p m)^d ∧
    Nat.card Φ ≤ Nat.card Ψ * (Nat.card μ.ker * (p ^ padicValNat p m)^d) := by
  sorry

open scoped Classical in
/-- Exact basis count under arbitrary positive series subdivision and the stable
genus bound. In a cycle matroid the bases are spanning forests, hence spanning
trees in the connected case. The cardinality and corank hypotheses express the
edge and cycle-rank bounds of a stable genus-g dual graph. -/
theorem series_tree_count.{u} {E : Type u} [Fintype E] (M : Matroid E) (hE : M.E = univ)
    (l : E → ℕ) (hl : ∀ e, 0 < l e) (g : ℕ)
    (edges : Fintype.card E ≤ 3*g-3) (cycles : M✶.eRank ≤ g) :
    let count := Nat.card {S : Set ((e : E) × Fin (l e)) // (seriesExpansion M l).IsBase S}
    count = ∑ T : {T : Set E // M.IsBase T}, ∏ e : {e // e ∉ T.val}, l e.val ∧
    count ≤ 2^(3*g-3) * (max 1 (∑ e, l e))^g := by
  sorry

/-- The prime-norm split of Proposition 4.1, over the actual finite places of K.
The nonnegative integer at each place records node thickness, and c denotes a
positive local factor with the indicated pointwise bound. The budget includes
the logarithmic norm of the bad-prime radical and the weighted thickness sum. -/
theorem wigert_prime_norm_bound.{u} {K : Type u} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (t c : FinitePlace K → ℕ) (g D : ℕ)
    (hD : Module.finrank ℚ K ≤ D) (B M : ℝ) (hB : 1 ≤ B) (hM : 3 ≤ M)
    (budget : ∑ v ∈ S, (1+(t v : ℝ))*log (v.maximalIdeal.asIdeal.absNorm : ℝ) ≤ M)
    (hc : ∀ v ∈ S, 0 < c v ∧ (c v : ℝ) ≤ B*(max 1 (t v : ℝ))^g) :
    let C := (2+(D:ℝ)/9)*log B + 2*g + g*D*(1+log (1/log 2)/9)
    log ((∏ v ∈ S, c v : ℕ) : ℝ) ≤ C * (M/log M) + exp 9 / 9 * C := by
  sorry
end Tamagawa
