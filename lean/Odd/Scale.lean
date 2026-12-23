import Odd.Closing

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

def speed (n : ℕ) := L (P.stamp n) / R.U (P.stamp n)
def height (n : ℕ) := R.H (P.stamp n) / R.U (P.stamp n)
def deficit (n : ℕ) := 2 - P.speed n
def regular (n : ℕ) : Prop := P.count n = 1 ∧ 1.984 ≤ P.speed n ∧ P.height n ≤ 2.56

lemma speed_nn (n : ℕ) : 0 ≤ P.speed n := div_nonneg (L_nn (P.stamp_pos n)) (R.U_pos _).le
lemma height_nn (n : ℕ) : 0 ≤ P.height n := div_nonneg (R.H_nn _) (R.U_pos _).le
lemma count_nn (n : ℕ) : 0 ≤ P.count n := Nat.cast_nonneg _
lemma deficit_nn (B : BInput) {n : ℕ} (h : n < R.size) : 0 ≤ P.deficit n :=
  sub_nonneg.mpr ((div_le_iff₀ (R.U_pos _)).mpr (P.open_upper B h))
lemma speed_mul (n : ℕ) : P.speed n * R.U (P.stamp n) = L (P.stamp n) :=
  div_mul_cancel₀ _ (R.U_pos _).ne'
lemma height_mul (n : ℕ) : P.height n * R.U (P.stamp n) = R.H (P.stamp n) :=
  div_mul_cancel₀ _ (R.U_pos _).ne'

lemma speed_he {n : ℕ} (h : n < R.size) : P.speed n ≤ P.height n + 0.000001 := by
  apply (mul_le_mul_iff_left₀ (R.U_pos (P.stamp n))).mp
  rw [add_mul,P.speed_mul,P.height_mul]
  exact R.open_height (P.stamp_pending h) (P.stamp_pos _)

lemma step_w (B : BInput) {n : ℕ} (h : n < R.size) :
    R.H (P.stamp (n+1)) ≤ R.H (P.stamp n) + L (P.stamp n) +
      P.count n * (1.000001 * (R.U (P.stamp n) + L (P.stamp n))) := by
  rw [P.H_step h]
  have e := sum_le_sum fun i hi => P.w_upper B h (i := i) hi
  rw [sum_const, nsmul_eq_mul] at e
  exact add_le_add le_rfl e

lemma step_l {n : ℕ} (h : n < R.size) :
    R.U (P.stamp n) + L (P.stamp n) ≤ R.U (P.stamp (n+1)) := by
  unfold U
  rw [P.S_step h,P.H_step h]
  unfold eps
  linarith only [L_nn (P.stamp_pos n),sum_nonneg (s := P.closings n) (fun i _ => R.w_nn i)]

lemma step_u (B : BInput) {n : ℕ} (h : n < R.size) :
    R.U (P.stamp (n+1)) ≤ R.U (P.stamp n) + L (P.stamp n) +
      0.000001 * (1 + P.count n) * R.U (P.stamp n) := by
  have g : R.U (P.stamp (n+1)) = R.U (P.stamp n) + (1+eps) * L (P.stamp n) +
      eps * (R.H (P.stamp (n+1)) - R.H (P.stamp n)) := by
    unfold U
    rw [P.S_step h]
    ring
  rw [g]
  unfold eps
  have p := R.U_pos (P.stamp n)
  have e := P.open_upper B h
  linarith only [P.step_w B h, e, mul_le_mul_of_nonneg_left e (P.count_nn n),
    mul_nonneg (P.count_nn n) p.le, p]

lemma height_step (B : BInput) {n : ℕ} (h : n < R.size) :
    P.height (n+1) * (1 + P.speed n) ≤ P.height n + P.speed n +
      1.000001 * P.count n * (1 + P.speed n) := by
  apply (mul_le_mul_iff_left₀ (R.U_pos (P.stamp n))).mp
  have step := mul_le_mul_of_nonneg_left (P.step_l h) (P.height_nn (n+1))
  rw [P.height_mul] at step
  have e := P.step_w B h
  rw [← P.height_mul n, ← P.speed_mul n] at e
  rw [← P.speed_mul n] at step
  linarith only [step,e]

lemma step_log (B : BInput) {n : ℕ} (h : n < R.size) :
    R.U (P.stamp (n+1)) / R.U (P.stamp n) ≤
      3 - P.deficit n + 0.000001 * (1 + P.count n) := by
  apply (div_le_iff₀ (R.U_pos _)).mpr
  unfold deficit
  linarith only [P.step_u B h, P.speed_mul n]

lemma regular_speed {n : ℕ} (h : P.regular n) :
    1.984 * R.U (P.stamp n) ≤ L (P.stamp n) :=
  (le_div_iff₀ (R.U_pos _)).mp h.2.1

lemma regular_height {n : ℕ} (h : P.regular n) :
    R.H (P.stamp n) ≤ 2.56 * R.U (P.stamp n) :=
  (div_le_iff₀ (R.U_pos _)).mp h.2.2

lemma regular_lo {n : ℕ} (hn : n < R.size) (h : P.regular n) :
    2.984 * R.U (P.stamp n) ≤ R.U (P.stamp (n+1)) := by
  linarith only [P.step_l hn,P.regular_speed h]

lemma regular_hi (B : BInput) {n : ℕ} (hn : n < R.size) (h : P.regular n) :
    R.U (P.stamp (n+1)) ≤ 3.000002 * R.U (P.stamp n) := by
  have e := P.step_u B hn
  rw [h.1] at e
  linarith only [e,P.open_upper B hn]

lemma regular_next {n : ℕ} (hn : n < R.size) (h : P.regular n) (hj : P.regular (n+1)) :
    5.920 * R.U (P.stamp n) ≤ L (P.stamp (n+1)) := by
  linarith only [P.regular_lo hn h,P.regular_speed hj,R.U_pos (P.stamp n)]

end Genuine

end OPN.Table
