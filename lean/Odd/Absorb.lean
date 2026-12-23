import Odd.BaseHeights

open Finset
noncomputable section
namespace OPN

lemma base_room (s : ℕ) (hs : 150000 ≤ s) :
    (10:ℝ)^13 * 2.899^s ≤ 2.9^s := by
  let r : ℝ := 2.9/2.899
  have hr : 1 ≤ r := by unfold r; norm_num
  have lo : (2:ℝ) ≤ r^3000 := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith only [hr] : -1 ≤ r) 3000)
    unfold r; norm_num
  have bound : (10:ℝ)^13 ≤ r^s := by
    have g := (show (10:ℝ)^13 ≤ 2^50 by norm_num).trans (pow_le_pow_left₀ (by norm_num) lo 50)
    rw [← pow_mul] at g
    exact g.trans (pow_le_pow_right₀ hr hs)
  rw [show r = (2.9:ℝ)/2.899 from rfl,div_pow] at bound
  exact (le_div_iff₀ (by positivity)).mp bound

lemma absorb_price (s : ℕ) :
    Real.exp (2*cutoff) + 10^13 * (2.899:ℝ)^s ≤ Real.exp (3*cutoff) + (2.9:ℝ)^s := by
  have h : (10:ℝ)^6 ≤ cutoff := by unfold cutoff; linarith only [budget_nn]
  rcases le_or_gt 150000 s with hs|hs
  · exact add_le_add (Real.exp_le_exp.mpr (by linarith only [h])) (base_room s hs)
  have small : (10:ℝ)^13 * (2.899:ℝ)^s ≤ Real.exp (2*cutoff) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    have h1 : (s:ℝ) ≤ 150000 := by exact_mod_cast hs.le
    push_cast
    linarith only [h,h1, Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show (0:ℝ) < 2.899 by norm_num))
        (Nat.cast_nonneg s)]
  have ha : (2:ℝ) ≤ Real.exp cutoff := by linarith only [h,Real.add_one_le_exp cutoff]
  refine le_trans ?_ (le_add_of_nonneg_right (show (0:ℝ) ≤ 2.9^s by positivity))
  rw [show 3*cutoff = cutoff + 2*cutoff by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right ha (Real.exp_pos (2*cutoff)).le,small]

end OPN
