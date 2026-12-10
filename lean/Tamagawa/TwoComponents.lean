/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

@[expose] public section
namespace Tamagawa

/-- Degree-zero divisors on the two vertices of the split thickness-two fiber. -/
def degreeZero : AddSubgroup (ℤ × ℤ) :=
  ((AddMonoidHom.fst ℤ ℤ) + (AddMonoidHom.snd ℤ ℤ)).ker

/-- Intersection matrix with diagonal −2 and off-diagonal 2, restricted on the
target to degree-zero divisors. -/
def splitIntersection : (ℤ × ℤ) →+ degreeZero where
  toFun z := ⟨(-2*z.1+2*z.2, 2*z.1-2*z.2), by change (-2*z.1+2*z.2)+(2*z.1-2*z.2) = 0; ring⟩
  map_zero' := by apply Subtype.ext; ext <;> norm_num
  map_add' := by intro a b; apply Subtype.ext; ext <;> dsimp <;> ring

/-- The graph component group of the split thickness-two fiber in Theorem 1.3
is cyclic of order two. The paper obtains this matrix from the resolution. -/
noncomputable def split_component_group : (degreeZero ⧸ splitIntersection.range) ≃+ ZMod 2 := by
  let π : degreeZero →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp ((AddMonoidHom.fst ℤ ℤ).comp degreeZero.subtype)
  have hker : splitIntersection.range = π.ker := by
    ext z
    change (∃ v, splitIntersection v = z) ↔ (z.val.1 : ZMod 2) = 0
    constructor
    · rintro ⟨v,rfl⟩
      change ((-2*v.1+2*v.2 : ℤ) : ZMod 2) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (-2*v.1+2*v.2) 2).mpr
      refine ⟨-v.1 + v.2, ?_⟩
      change (-2*v.1+2*v.2:ℤ) = 2*(-v.1+v.2)
      omega
    · intro hz
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd z.val.1 2).mp hz
      obtain ⟨k,hk⟩ := h
      refine ⟨(0,k),Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (-2*0+2*k:ℤ) = z.val.1
        omega
      · have hs : z.val.1+z.val.2 = 0 := z.property
        change (2*0-2*k:ℤ) = z.val.2
        omega
  have surj : Function.Surjective π := fun z => ⟨⟨((z.val:ℤ),-(z.val:ℤ)),by change _+_=(0:ℤ); simp⟩,by simp [π]⟩
  rw [hker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective π surj
end Tamagawa
