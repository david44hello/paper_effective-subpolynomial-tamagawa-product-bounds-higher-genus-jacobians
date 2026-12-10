/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set Matroid
namespace Tamagawa

/-- Replacing each edge by a series class: pull the dual matroid back along
the projection from individual segments to edges, then dualize. -/
def seriesExpansion {E : Type*} (M : Matroid E) (length : E → ℕ) :
    Matroid ((e : E) × Fin (length e)) := (M✶.comap Sigma.fst)✶

private def selected {E : Type*} {l : E → ℕ} (T : Set E)
    (f : (e : {e // e ∉ T}) → Fin (l e.val)) : Set ((e : E) × Fin (l e)) :=
  {x | ∃ h : x.1 ∉ T, f ⟨x.1,h⟩ = x.2}

private lemma image_selected {E : Type*} {l : E → ℕ} (T : Set E)
    (f : (e : {e // e ∉ T}) → Fin (l e.val)) :
    Sigma.fst '' selected T f = Tᶜ := by
  ext e
  constructor
  · rintro ⟨⟨e,i⟩,⟨h,_⟩,rfl⟩
    exact h
  · intro h
    exact ⟨⟨e,f ⟨e,h⟩⟩,⟨h,rfl⟩,rfl⟩

private theorem expanded_iff {E : Type*} (M : Matroid E) (hE : M.E = univ)
    (l : E → ℕ) (hl : ∀ e, 0 < l e) (S : Set ((e : E) × Fin (l e))) :
    (seriesExpansion M l).IsBase S ↔ M.IsBase (Sigma.fst '' Sᶜ)ᶜ ∧ Sᶜ.InjOn Sigma.fst := by
  have surj : Function.Surjective (Sigma.fst : ((e : E) × Fin (l e)) → E) :=
    fun e => ⟨⟨e,⟨0,hl e⟩⟩,rfl⟩
  have hg : (M✶.comap (Sigma.fst : ((e : E) × Fin (l e)) → E)).E = univ := by simp [hE]
  have hb (Z : Set E) : M✶.IsBasis Z univ ↔ M✶.IsBase Z := by
    simpa only [dual_ground,hE] using (Matroid.isBasis_ground_iff (M := M✶) (B := Z))
  unfold seriesExpansion
  rw [dual_isBase_iff (by rw [hg]; exact subset_univ _), hg, ← compl_eq_univ_sdiff, comap_isBase_iff]
  simp only [dual_ground,preimage_univ,image_univ,surj.range_eq,subset_univ,and_true,hb,
    dual_isBase_iff',hE,← compl_eq_univ_sdiff]


private theorem expansion_equiv {E : Type*} (M : Matroid E) (hE : M.E = univ)
    (l : E → ℕ) (hl : ∀ e, 0 < l e) :
    Nonempty ((Σ T : {T : Set E // M.IsBase T}, (e : {e // e ∉ T.val}) → Fin (l e.val)) ≃
      {S : Set ((e : E) × Fin (l e)) // (seriesExpansion M l).IsBase S}) := by
  classical
  let mk (z : Σ T : {T : Set E // M.IsBase T}, (e : {e // e ∉ T.val}) → Fin (l e.val)) :
      {S : Set ((e : E) × Fin (l e)) // (seriesExpansion M l).IsBase S} :=
    ⟨(selected z.1.val z.2)ᶜ, by
      rw [expanded_iff M hE l hl,compl_compl,image_selected,compl_compl]
      refine ⟨z.1.property,?_⟩
      rintro ⟨e,i⟩ ⟨h,hi⟩ ⟨e',j⟩ ⟨h',hj⟩ (rfl : e = e')
      exact Sigma.ext rfl (heq_of_eq (hi.symm.trans hj))⟩
  refine ⟨Equiv.ofBijective mk ⟨?_,?_⟩⟩
  · rintro ⟨⟨T,hT⟩,f⟩ ⟨⟨U,hU⟩,g⟩ h
    have hh : selected T f = selected U g := compl_injective (congrArg Subtype.val h)
    have eq := congrArg (fun s => Sigma.fst '' s) hh
    simp only [image_selected] at eq
    obtain rfl := compl_injective eq
    congr 1
    funext e
    have hmem : (⟨e.val,f e⟩ : (i : E) × Fin (l i)) ∈ selected T g :=
      hh ▸ (show (⟨e.val,f e⟩ : (i : E) × Fin (l i)) ∈ selected T f from ⟨e.property,rfl⟩)
    exact hmem.choose_spec.symm
  · rintro ⟨S,hS⟩
    obtain ⟨hB,hinj⟩ := (expanded_iff M hE l hl S).mp hS
    let T := (Sigma.fst '' Sᶜ)ᶜ
    have existsSeg (e : {e // e ∉ T}) : ∃ j : Fin (l e.val), (⟨e.val,j⟩ : (i : E) × Fin (l i)) ∈ Sᶜ := by
      have h : e.val ∈ Sigma.fst '' Sᶜ := by simpa [T] using e.property
      obtain ⟨⟨a,j⟩,hj,he⟩ := h
      obtain rfl : a = e.val := he
      exact ⟨j,hj⟩
    choose f hf using existsSeg
    refine ⟨⟨⟨T,hB⟩,f⟩,Subtype.ext ?_⟩
    change (selected T f)ᶜ = S
    apply compl_injective
    rw [compl_compl]
    ext ⟨e,i⟩
    constructor
    · rintro ⟨he,hh⟩
      change f ⟨e,he⟩ = i at hh
      rw [← hh]
      exact hf ⟨e,he⟩
    · intro hi
      have he : e ∉ T := by simpa [T] using (mem_image_of_mem Sigma.fst hi)
      exact ⟨he, Sigma.mk.inj_iff.mp (hinj (hf ⟨e,he⟩) hi rfl) |>.2 |> eq_of_heq⟩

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
  classical
  obtain ⟨equiv⟩ := expansion_equiv M hE l hl
  have formula := Nat.card_congr equiv.symm
  rw [Nat.card_sigma] at formula
  simp only [Nat.card_pi, Nat.card_fin] at formula
  refine ⟨formula,formula.le.trans ?_⟩
  let D := max 1 (∑ e, l e)
  have hD : 1 ≤ D := le_max_left .. 
  have term (T : {T : Set E // M.IsBase T}) : (∏ e : {e // e ∉ T.val}, l e.val) ≤ D^g := by
    have card : Fintype.card {e // e ∉ T.val} ≤ g := by
      have h := T.property.encard_compl_eq.trans_le cycles
      rw [hE, ← compl_eq_univ_sdiff, Set.encard, ENat.card_eq_coe_fintype_card] at h
      exact_mod_cast h
    calc _ ≤ ∏ _e : {e // e ∉ T.val}, D := Finset.prod_le_prod fun e _ =>
               (Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.val)).trans (le_max_right ..)
         _ = D ^ Fintype.card {e // e ∉ T.val} := by simp
         _ ≤ _ := Nat.pow_le_pow_right hD card
  have hb : Fintype.card {T : Set E // M.IsBase T} ≤ 2^(3*g-3) := by
    have h := Fintype.card_le_of_injective _ (Subtype.val_injective (p := M.IsBase))
    exact h.trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) edges)
  exact (Finset.sum_le_sum (fun T _ => term T)).trans (by simpa using Nat.mul_le_mul_right (D^g) hb)
end Tamagawa
