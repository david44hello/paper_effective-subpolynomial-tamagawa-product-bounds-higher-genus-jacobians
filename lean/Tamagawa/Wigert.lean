/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Tamagawa.PlaceLabels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Tamagawa
open Real NumberField Module
variable {K : Type*} [Field K] [NumberField K]

private lemma count_small (s : Finset (FinitePlace K)) (N : FinitePlace K → ℕ)
    (hN : ∀ v ∈ s, v.maximalIdeal.asIdeal.absNorm ≤ N v)
    (Y : ℝ) (hY : 0 ≤ Y) (small : ∀ v ∈ s, (N v : ℝ) ≤ Y) :
    (s.card : ℝ) ≤ finrank ℚ K * Y := by
  classical
  obtain ⟨label,hinj,hle⟩ := place_labels K
  let loc (v : s) : Fin ⌊Y⌋₊ × Fin (finrank ℚ K) :=
    (⟨(label v).1.val-1, by
      have h : (label v).1.val ≤ ⌊Y⌋₊ := Nat.le_floor
        ((Nat.cast_le.mpr ((hle v).trans (hN _ v.property))).trans (small _ v.property))
      have := (label v).1.property.pos
      omega⟩, (label v).2)
  have inj : Function.Injective loc := by
    intro x y h
    apply Subtype.ext
    apply hinj
    apply Prod.ext
    · apply Subtype.ext
      have hh := congrArg (fun z : Fin ⌊Y⌋₊ × Fin (finrank ℚ K) => (z.1 : ℕ)) h
      change (label x).1.val-1 = (label y).1.val-1 at hh
      have := (label x).1.property.pos
      have := (label y).1.property.pos
      omega
    · exact congrArg (fun z : Fin ⌊Y⌋₊ × Fin (finrank ℚ K) => z.2) h
  have hh := Fintype.card_le_of_injective loc inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hh
  have hr := Nat.cast_le (α := ℝ).mpr hh
  rw [Nat.cast_mul, mul_comm] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hY) (Nat.cast_nonneg _))

private lemma cutoff_log {X : ℝ} (hX : exp 9 < X) :
    log X / 2 ≤ log (X/(log X)^2) := by
  have hpos := (exp_pos 9).trans hX
  let t := log X
  have ht : 9 < t := (lt_log_iff_exp_lt hpos).mpr hX
  have h9 : 4*log 9 ≤ (9:ℝ) := by
    have hnum : (9:ℝ)^4 < exp 9 := calc
      _ < (27/10:ℝ)^9 := by norm_num
      _ ≤ (exp 1)^9 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 9 := by rw [← exp_nat_mul]; norm_num
    have h := log_le_log (by norm_num) hnum.le
    rw [log_pow,log_exp] at h
    norm_num at h
    linarith only [h]
  have htpos : 0 < t := by linarith
  have hz := log_le_sub_one_of_pos (div_pos htpos (by norm_num : (0:ℝ)<9))
  rw [log_div htpos.ne' (by norm_num)] at hz
  change t/2 ≤ log (X/t^2)
  rw [log_div hpos.ne' (pow_ne_zero _ htpos.ne'), log_pow]
  change t/2 ≤ t - _ 
  norm_num
  linarith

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
  classical
  let N := fun v : FinitePlace K => v.maximalIdeal.asIdeal.absNorm
  let X := M+exp 9
  let l := log X
  let Y := X/l^2
  let Z := X/l
  let a := log (1/log 2)
  let C : ℝ := (2+(D:ℝ)/9)*log B + 2*g + (g:ℝ)*D*(1+a/9)
  have hX : exp 9 < X := by dsimp [X]; linarith
  have hXp : 0 < X := (exp_pos _).trans hX
  have hl : 9 < l := (lt_log_iff_exp_lt hXp).mpr hX
  have hl0 : 0 < l := by linarith
  have hY : 0 < Y := div_pos hXp (sq_pos_of_pos hl0)
  have hZ : 0 < Z := div_pos hXp hl0
  have hlY : l/2 ≤ log Y := cutoff_log hX
  have hL : 0 ≤ log B := log_nonneg hB
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 ≤ a := log_nonneg ((one_le_div h2).mpr (by linarith [log_two_lt_d9]))
  obtain ⟨label,_,labels⟩ := place_labels K
  have hN (v : FinitePlace K) : 2 ≤ N v := (label v).1.property.two_le.trans (labels v)
  have hlog (v : FinitePlace K) : log 2 ≤ log (N v : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hN v)
  have hcost (v : FinitePlace K) : 0 ≤ (1+(t v:ℝ))*log (N v : ℝ) :=
    mul_nonneg (by positivity) (h2.le.trans (hlog v))
  let small := S.filter fun v => (N v : ℝ) ≤ Y
  have hcard : (small.card : ℝ) ≤ D*Y := (count_small small N (fun _ _ => le_rfl) Y hY.le
    (fun _ h => (Finset.mem_filter.mp h).2)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) hY.le)
  let F := log B + (g:ℝ)*(l+a)
  have hF : 0 ≤ F := add_nonneg hL (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hl0.le ha))
  let big := fun v : FinitePlace K => (2/l) * (log B + g*(t v : ℝ)) * log (N v : ℝ)
  have hbig (v : FinitePlace K) : 0 ≤ big v := by dsimp [big]; have := hlog v; positivity
  have per (v : FinitePlace K) (hv : v ∈ S) :
      log (c v : ℝ) ≤ (if (N v : ℝ) ≤ Y then F else 0) + big v := by
    have hc' := log_le_log (Nat.cast_pos.mpr (hc v hv).1) (hc v hv).2
    have hMx : 0 < max 1 (t v : ℝ) := zero_lt_one.trans_le (le_max_left ..)
    rw [log_mul (zero_lt_one.trans_le hB).ne' (pow_pos hMx _).ne', log_pow] at hc'
    split_ifs with hs
    · have hvBudget := (Finset.single_le_sum (f := fun w => (1+(t w:ℝ))*log (N w : ℝ))
        (fun w _ => hcost w) hv).trans budget
      have ht2 : t v * log 2 ≤ X := by
        dsimp [X]
        nlinarith only [hvBudget,hlog v,mul_le_mul_of_nonneg_left (hlog v) (Nat.cast_nonneg (t v)), exp_pos 9,h2]
      have hx2 : log 2 ≤ X := by dsimp [X]; linarith [exp_pos 9, log_two_lt_d9]
      have ht' : max 1 (t v : ℝ) ≤ X/log 2 := max_le ((le_div_iff₀ h2).mpr (by simpa using hx2))
        ((le_div_iff₀ h2).mpr ht2)
      have hh := log_le_log hMx ht'
      rw [log_div hXp.ne' h2.ne'] at hh
      have hid : a = -log (log 2) := by simp [a, one_div]
      have hz : log (max 1 (t v : ℝ)) ≤ l+a := by simpa [l,hid,sub_eq_add_neg] using hh
      exact (hc'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) _)).trans
        (le_add_of_nonneg_right (hbig v))
    · have hh := hlY.trans (log_le_log hY (le_of_not_ge hs))
      have fac : 1 ≤ (2/l) * log (N v : ℝ) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hl0]; linarith
      have ht' : log (max 1 (t v:ℝ)) ≤ t v := by
        rcases le_total 1 (t v : ℝ) with h | h
        · rw [max_eq_right h]; linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le h)]
        · simp [max_eq_left h]
      have hb := add_le_add_right (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg g : (0:ℝ) ≤ g)) (log B)
      have hn : 0 ≤ log B + g*(t v : ℝ) := by positivity
      dsimp [big]
      rw [zero_add, mul_right_comm]
      exact (hc'.trans hb).trans (le_mul_of_one_le_left hn fac)
  have hnorm : ∑ v ∈ S, log (N v : ℝ) ≤ X := by
    apply le_trans (Finset.sum_le_sum (fun v _ => show log (N v : ℝ) ≤ (1+t v)*log (N v : ℝ) by
      nlinarith [mul_nonneg (Nat.cast_nonneg (t v)) (h2.le.trans (hlog v))]))
    exact budget.trans (by dsimp [X]; linarith [exp_pos 9])
  have hmass : ∑ v ∈ S, (t v : ℝ)*log (N v : ℝ) ≤ X := by
    apply le_trans (Finset.sum_le_sum (fun v _ => show (t v:ℝ)*log (N v : ℝ) ≤ (1+t v)*log (N v : ℝ) by
      nlinarith [h2.le.trans (hlog v)]))
    exact budget.trans (by dsimp [X]; linarith [exp_pos 9])
  have hsum := Finset.sum_le_sum per
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  change _ ≤ (∑ _v ∈ small, F) + ∑ v ∈ S, big v at hsum
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have hbnd : ∑ v ∈ S, big v ≤ (2/l)*(log B*X+(g:ℝ)*X) := by
    unfold big
    simp_rw [mul_assoc, add_mul, mul_assoc]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  have simpY : l*Y = Z := by dsimp [Y,Z]; field_simp
  have Yle : Y ≤ Z/9 := (le_div_iff₀ (by norm_num)).mpr (by nlinarith [mul_le_mul_of_nonneg_right hl.le hY.le])
  have splitSmall : (D:ℝ)*Y*F ≤ D*((log B/9+(g:ℝ)*(1+a/9))*Z) := by
    have h1 := mul_le_mul_of_nonneg_right Yle hL
    have h2' := mul_le_mul_of_nonneg_right Yle ha
    dsimp [F]
    calc _ = D*(Y*log B + g*(Z+Y*a)) := by rw [← simpY]; ring
         _ ≤ D*((Z/9)*log B + g*(Z+(Z/9)*a)) := by gcongr
         _ = _ := by ring
  have total : (∑ v ∈ S, log (c v : ℝ)) ≤ C*Z := calc
    _ ≤ (D:ℝ)*Y*F + (2/l)*(log B*X+(g:ℝ)*X) := hsum.trans
      (add_le_add (mul_le_mul_of_nonneg_right hcard hF) hbnd)
    _ ≤ _ := (add_le_add_left splitSmall _).trans_eq (by dsimp [C,Z]; ring)
  have lM : 0 < log M := log_pos (by linarith)
  have MX : M ≤ X := by dsimp [X]; linarith [exp_pos 9]
  have hz : Z ≤ M/log M + exp 9/9 := by
    unfold Z
    change (M+exp 9)/l ≤ _
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left (by linarith) lM (log_le_log (by linarith) MX))
      (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) hl.le)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change log _ ≤ C*(M/log M)+exp 9/9*C
  rw [Nat.cast_prod, log_prod (fun v h => (Nat.cast_pos.mpr (hc v h).1).ne')]
  exact total.trans ((mul_le_mul_of_nonneg_left hz hC).trans_eq (by ring))
end Tamagawa
