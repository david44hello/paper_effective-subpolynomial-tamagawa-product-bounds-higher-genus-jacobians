/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Tamagawa

private lemma padic_lattice_index (p d m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    (nsmulAddMonoidHom (α := Fin d → ℤ_[p]) m).range.index = (p ^ padicValNat p m)^d := by
  classical
  let k := padicValNat p m
  have hm' : (m : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hv : ((m : ℤ_[p]).valuation : ℤ) = k := by
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  have he : (m : ℤ_[p]).valuation = k := by exact_mod_cast hv
  have hs : Ideal.span ({(m : ℤ_[p])} : Set ℤ_[p]) = Ideal.span {(p : ℤ_[p])^k} := by
    have h := PadicInt.unitCoeff_spec hm'
    rw [he] at h
    conv_lhs => rw [h]
    rw [Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hm').isUnit]
  let π : (Fin d → ℤ_[p]) →+ (Fin d → ZMod (p^k)) :=
    { toFun := fun v i => PadicInt.toZModPow k (v i)
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  have surj : Function.Surjective π := fun x =>
    ⟨fun i => ((x i).val : ℤ_[p]), funext fun i => by simp [π]⟩
  have hker : π.ker = (nsmulAddMonoidHom (α := Fin d → ℤ_[p]) m).range := by
    ext x
    change (π x = 0) ↔ ∃ v : Fin d → ℤ_[p], m • v = x
    have one (z : ℤ_[p]) : PadicInt.toZModPow k z = 0 ↔ (m : ℤ_[p]) ∣ z := by
      change z ∈ RingHom.ker (PadicInt.toZModPow k) ↔ _
      rw [PadicInt.ker_toZModPow, ← hs, Ideal.mem_span_singleton]
    constructor
    · intro hx
      choose y hy using fun i => (one (x i)).mp (congrFun hx i)
      exact ⟨y,funext fun i => by simpa [nsmul_eq_mul] using (hy i).symm⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i => (one _).mpr ⟨y i, by simp [nsmul_eq_mul]⟩
  rw [← hker, AddSubgroup.index_ker, π.range_eq_top.mpr surj]
  simp [k]

private lemma index_transfer {A : Type*} [AddCommGroup A] (U : AddSubgroup A) [U.FiniteIndex]
    (m : ℕ) (hinj : Function.Injective (nsmulAddMonoidHom (α := U) m)) :
    let f := nsmulAddMonoidHom (α := A) m
    f.range.index = Nat.card f.ker * (nsmulAddMonoidHom (α := U) m).range.index := by
  classical
  let f := nsmulAddMonoidHom (α := A) m
  have disj : U ⊓ f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h : nsmulAddMonoidHom (α := U) m ⟨x,hx.1⟩ = 0 := Subtype.ext hx.2
    have hzero := hinj (h.trans (map_zero _).symm)
    exact congrArg Subtype.val hzero
  have rel : U.relIndex (U ⊔ f.ker) = Nat.card f.ker := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, disj, AddSubgroup.relIndex_bot_left]
  have hsub : U.map f ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact U.nsmul_mem hx m
  have hrel : (U.map f).relIndex U = (nsmulAddMonoidHom (α := U) m).range.index := by
    simp only [f, AddSubgroup.relIndex, AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
  have hI := AddSubgroup.relIndex_mul_index (show U ≤ U ⊔ f.ker from le_sup_left)
  rw [rel] at hI
  have hc : (U ⊔ f.ker).index ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hI
    exact U.finiteIndex_iff.mp inferInstance hI.symm
  have h := AddSubgroup.relIndex_mul_index hsub
  rw [hrel, U.index_map, ← hI] at h
  change f.range.index = _
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc)
    (by simpa [f,mul_comm,mul_assoc,mul_left_comm] using h.symm)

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
  classical
  let μ := nsmulAddMonoidHom (α := A) m
  let ν := nsmulAddMonoidHom (α := Φ) m
  have hinj : Function.Injective (nsmulAddMonoidHom (α := U) m) := by
    intro x y h
    apply lattice.injective
    funext i
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℤ_[p]) ≠ 0)
    have hh := congrArg (fun z => lattice z i) h
    simpa [nsmul_eq_mul] using hh
  have eq := index_transfer U m hinj
  have idx := AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := U) m).range lattice
  rw [AddEquiv.map_range_nsmulAddMonoidHom, padic_lattice_index p d m hm] at idx
  rw [← idx] at eq
  refine ⟨eq, ?_⟩
  have hker : α.ker ≤ ν.ker := by
    intro x hx
    change m • x = 0
    rw [← trace, show α x = 0 from hx,map_zero]
  have hef : μ.range.map q = ν.range := by
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨q a, (q.map_nsmul m a).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := hq y
      exact ⟨μ a,⟨_,rfl⟩,q.map_nsmul m a⟩
  have hpos : 0 < μ.range.index := by
    have htor : Finite μ.ker := by
      let f : μ.ker → A ⧸ U := fun a => QuotientAddGroup.mk a.val
      apply Finite.of_injective f
      intro a b h
      have hab : a.val-b.val ∈ U := QuotientAddGroup.eq_iff_sub_mem.mp h
      have h0 : μ (a.val-b.val) = 0 := by rw [map_sub,a.property,b.property,sub_self]
      have hine : nsmulAddMonoidHom (α := U) m ⟨a.val-b.val,hab⟩ = 0 := Subtype.ext h0
      have hz := hinj (hine.trans (map_zero _).symm)
      exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hz))
    change 0 < (nsmulAddMonoidHom (α := A) m).range.index
    rw [eq]
    change 0 < Nat.card μ.ker * _
    exact Nat.mul_pos Nat.card_pos (pow_pos (pow_pos (Fact.out : Nat.Prime p).pos _) _)
  have hi : ν.range.index ≤ μ.range.index := Nat.le_of_dvd hpos (hef ▸ μ.range.index_map_dvd hq)
  calc
    Nat.card Φ = Nat.card α.ker * Nat.card α.range := (AddSubgroup.card_mul_index α.ker).symm.trans
      (by rw [AddSubgroup.index_ker])
    _ ≤ Nat.card ν.ker * Nat.card Ψ := Nat.mul_le_mul (Nat.card_le_card_of_injective _ (Set.inclusion_injective hker))
      (Nat.card_le_card_of_injective _ Subtype.val_injective)
    _ ≤ Nat.card Ψ * (Nat.card μ.ker * (p ^ padicValNat p m)^d) := by
      rw [← AddSubgroup.index_range, mul_comm, ← eq]
      exact Nat.mul_le_mul_left _ hi
end Tamagawa
