import Odd.Charge

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

lemma loss_shift (B : BInput) :
    ∑ n ∈ range R.size, P.lossAt (n+1) ≤ (∑ n ∈ range R.size, P.lossAt n) + 2 := by
  have h := sum_range_sub P.lossAt R.size
  rw [sum_sub_distrib] at h
  have ht : P.lossAt R.size = 2 := if_neg (lt_irrefl _)
  linarith only [h,ht,P.loss_ge B 0]

lemma sum_loss (B : BInput) :
    0.038 * ((R.size:ℝ)/6 - 1) - 6 - 0.000002 * R.size ≤
      6 * ∑ n ∈ range R.size, P.lossAt n := by
  have a := sum_le_sum (s := range R.size) fun n hn => P.cost B (mem_range.mp hn)
  rw [sum_range_sub (fun n => buffer (P.height n))] at a
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, mul_one,P.sum_count] at a
  have h0 : buffer (P.height 0) = 0 := by
    unfold height buffer
    rw [P.start_H,zero_div]
    norm_num
  linarith only [a,h0,buffer_pos (P.height R.size),P.loss_shift B,P.mark_many B R.size le_rfl]

def logscale (n : ℕ) := Real.log (R.U (P.stamp n))

lemma capital_pos : 0 < R.capital := by
  unfold capital
  have := budget_nn
  have := L_nn R.h_pos
  positivity

lemma scale_zero : P.logscale 0 = Real.log R.capital := by
  rw [logscale, U, P.start_S,P.start_H]
  ring_nf

lemma log_step (B : BInput) {n : ℕ} (h : n < R.size) :
    growthBase * (P.logscale (n+1) - P.logscale n - Real.log growthBase) ≤
      0.001 - P.lossAt n + 0.000001 * (1 + P.count n) := by
  rw [lossAt,if_pos h]
  exact log_tangent (R.U_pos _) (R.U_pos _) (P.step_log B h)

theorem saved (B : BInput) :
    P.logscale R.size + 0.00001 * R.size ≤
      Real.log R.capital + R.size * Real.log growthBase + 1 := by
  have a := sum_le_sum (s := range R.size) fun n hn => P.log_step B (mem_range.mp hn)
  rw [← mul_sum, sum_sub_distrib, sum_range_sub, P.scale_zero] at a
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, mul_one,P.sum_count] at a
  unfold growthBase at *
  linarith only [a,P.sum_loss B,Nat.cast_nonneg (α := ℝ) R.size]

lemma end_lower :
    eps * L R.value ≤ R.U (P.stamp R.size) := by
  rw [U,H,P.stamp_end,R.last_mass]
  exact le_add_of_nonneg_left (add_nonneg (capital_pos.le)
    (mul_nonneg (by norm_num [eps]) (R.S_nn _)))

lemma end_upper (B : BInput) :
    R.U (P.stamp R.size) * (1 + 0.00001 * R.size) ≤
      R.capital * growthBase ^ R.size * 3 := by
  have z := Real.exp_le_exp.mpr (P.saved B)
  have hr : 0 < growthBase := by norm_num [growthBase]
  rw [logscale, Real.exp_add, Real.exp_log (R.U_pos _), Real.exp_add, Real.exp_add,
    Real.exp_log (capital_pos (R := R)),Real.exp_nat_mul, Real.exp_log hr] at z
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (R.U_pos _).le)
    (z.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg capital_pos.le (pow_pos hr _).le)))
  · rw [add_comm]
    exact Real.add_one_le_exp _
  · linarith [Real.exp_one_lt_d9]

end Genuine

end OPN.Table
