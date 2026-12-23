import Odd.Log

open Finset
noncomputable section
namespace OPN

variable {α : Type*} (w : α → ℝ) (s : Finset α)

lemma sum_weight (h : ∀ i ∈ s, 1/3 ≤ w i) : (s.card:ℝ) / 3 ≤ ∑ i ∈ s, w i := by
  have g := Finset.sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at g
  linarith only [g]

lemma pair_weight (h : ∀ i ∈ s, 1/3 ≤ w i) :
    1 + ∑ i ∈ s, w i + ((s.card:ℝ) - 1) / 6 * ∑ i ∈ s, w i ≤
      ∏ i ∈ s, (1 + w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hw := h i (mem_insert_self ..)
    have hs : ∀ j ∈ s, 1/3 ≤ w j := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, prod_insert hi]
    have s0 := sum_weight w s hs
    have s1 : 0 ≤ ∑ j ∈ s, w j := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
    have w0 : 0 ≤ w i := by linarith
    have h1 : 1 + ∑ j ∈ s, w j ≤ ∏ j ∈ s, (1 + w j) := by
      rcases s.eq_empty_or_nonempty with rfl|hne
      · simp
      have hc : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hne
      nlinarith only [ih hs, hc, s1]
    linarith only [ih hs, mul_le_mul_of_nonneg_left h1 w0, mul_le_mul_of_nonneg_right hw s1,
      mul_le_mul_of_nonneg_left s0 w0]

lemma block_charge (x : α → ℕ) {T : ℝ} (hT : 6 ≤ T)
    (hw : ∀ i ∈ s, 1/3 ≤ w i) (hx : ∀ i ∈ s, L (x i) ≤ T + s.card - 1) :
    T + ∑ i ∈ s, w i * L (x i) ≤ T * ∏ i ∈ s, (1 + w i) := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  have hc : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hne
  have h0 (i) (hi : i ∈ s) : 0 ≤ w i := by linarith [hw i hi]
  have h := Finset.sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left (hx i hi) (h0 i hi)
  rw [← sum_mul] at h
  have a := mul_le_mul_of_nonneg_left (pair_weight w s hw) (show 0 ≤ T by linarith)
  have b := mul_nonneg (sub_nonneg.mpr hc) (sum_nonneg h0)
  linarith only [h,a,mul_le_mul_of_nonneg_right hT b]

lemma reciprocal_sum (x : α → ℕ) {E : ℝ}
    (h : ∀ B ⊆ s, B.Nonempty → ∃ i ∈ B, (1:ℝ) / x i ≤ E * (1/2)^(B.card - 1)) :
    ∑ i ∈ s, (1:ℝ) / x i ≤ 2 * E * (1 - (1/2)^s.card) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hi,hsmall⟩ := h s (Subset.rfl) hne
    have g := ih (s.erase i) (erase_ssubset hi)
      (fun B hB => h B (hB.trans (erase_subset i s)))
    rw [← add_sum_erase s _ hi, ← card_erase_add_one hi, pow_succ]
    rw [← card_erase_of_mem hi] at hsmall
    linarith only [g,hsmall]

lemma find_block (x : α → ℕ) {T : ℝ}
    (hx : ∀ i ∈ s, 0 < x i)
    (hd : 1 ≤ Real.exp (T - 6) * ∑ i ∈ s, (1:ℝ) / x i) :
    ∃ i ∈ s, L (x i) ≤ T + (s.filter fun j => x j ≤ x i).card - 1 := by
  by_contra! h
  have hr : ∑ i ∈ s, (1:ℝ) / x i ≤ 2 * Real.exp (-T) * (1 - (1/2)^s.card) := by
    apply reciprocal_sum s x
    intro B hB hne
    obtain ⟨i,hi,him⟩ := exists_max_image B x hne
    refine ⟨i,hi,?_⟩
    have hcard : (B.card:ℝ) ≤ (s.filter fun j => x j ≤ x i).card := by
      exact_mod_cast card_le_card (show B ⊆ s.filter (fun j => x j ≤ x i) from
        fun j hj => mem_filter.mpr ⟨hB hj,him j hj⟩)
    have hlog : T + (B.card - 1:ℕ) * L 2 ≤ L (x i) := by
      have hc : ((B.card - 1:ℕ):ℝ) = B.card - (1:ℝ) := by
        rw [Nat.cast_sub (card_pos.mpr hne), Nat.cast_one]
      have h0 := mul_le_mul_of_nonneg_left L_two (Nat.cast_nonneg (α := ℝ) (B.card - 1))
      linarith only [h0,hc,hcard,h i (hB hi)]
    have z := Real.exp_le_exp.mpr (neg_le_neg hlog)
    rw [Real.exp_neg, L_exp (hx _ (hB hi)), neg_add, Real.exp_add, ← mul_neg,
        Real.exp_nat_mul, Real.exp_neg (L 2), L_exp (by decide : 0 < 2)] at z
    simpa only [Nat.cast_ofNat, one_div] using z
  have hh : ∑ i ∈ s, (1:ℝ) / x i ≤ 2 * Real.exp (-T) :=
    hr.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  have h1 := hd.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add, show T - 6 + -T = -6 by ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h1
  linarith [Real.add_one_le_exp (6:ℝ)]

end OPN
