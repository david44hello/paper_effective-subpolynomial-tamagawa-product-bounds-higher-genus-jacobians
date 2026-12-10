/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Tamagawa.Subdivision
public import Tamagawa.LocalIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Finset
namespace Tamagawa

/-- The stability and arithmetic-genus count for a finite dual multigraph.
The two endpoint maps count a loop twice. -/
theorem stable_edge_counts {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (left right : E → V) (weight : V → ℕ) (g : ℕ)
    (genus : g + Fintype.card V = Fintype.card E + 1 + ∑ v, weight v)
    (stable : ∀ v, 3 ≤ 2*weight v +
        (Finset.univ.filter (fun e => left e = v)).card + (Finset.univ.filter (fun e => right e = v)).card) :
    Fintype.card V ≤ 2*g-2 ∧ Fintype.card E ≤ 3*g-3 ∧ Fintype.card E+1-Fintype.card V ≤ g := by
  classical
  have endpoints (f : E → V) : ∑ v, (Finset.univ.filter (fun e => f e = v)).card = Fintype.card E := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset E))
      (t := (Finset.univ : Finset V)) f
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => stable v)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_add_distrib,
    ← Finset.mul_sum, endpoints] at ht
  push_cast at ht
  omega

/-- Specialization of the group-index result when m-torsion embeds in a
free rank-2g module over Z/mZ, as for geometric torsion of an abelian variety. -/
theorem wild_base_change_factor {A Φ Ψ : Type*} [AddCommGroup A]
    [AddCommGroup Φ] [Finite Φ] [AddCommGroup Ψ] [Finite Ψ]
    (U : AddSubgroup A) [U.FiniteIndex] (p g d m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (lattice : U ≃+ (Fin (g*d) → ℤ_[p])) (q : A →+ Φ) (hq : Function.Surjective q)
    (α : Φ →+ Ψ) (β : Ψ →+ Φ) (trace : ∀ x, β (α x) = m • x)
    (inj : (nsmulAddMonoidHom (α := A) m).ker ↪ (Fin (2*g) → ZMod m)) :
    Nat.card Φ ≤ m^(2*g) * (p^padicValNat p m)^(g*d) * Nat.card Ψ := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := (wild_component_index U p (g*d) m hm lattice q hq α β trace).2
  have bound := Nat.card_le_card_of_injective inj inj.injective
  simp only [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at bound
  rw [mul_comm]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound))

end Tamagawa
