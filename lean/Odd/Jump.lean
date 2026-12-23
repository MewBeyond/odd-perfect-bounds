import Odd.Factors
import Odd.GapArithmetic

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

def jump (n : ℕ) (i : ι) := R.gap (P.stamp (n+1)) * (R.q i * (R.q i - 1))

lemma jump_pos {n : ℕ} (hm : P.Middle n) (i : ι) : 0 < P.jump n i :=
  mul_pos (R.gap_pos (P.stamp_pending hm.inside)) (mul_pos (R.pos i) (R.subpos i))

lemma jump_log {n : ℕ} (hm : P.Middle n) {i : ι} (hi : P.closings n = {i}) :
    L (P.jump n i) + L (P.stamp (n+1)) ≤ L R.h + L R.size +
      R.H (P.stamp n) + L (P.stamp n) + L (R.y i) := by
  have hp := P.stamp_pending hm.inside
  rw [jump, L_mul (R.gap_pos hp) (mul_pos (R.pos i) (R.subpos i)), L_mul (R.pos i) (R.subpos i)]
  linarith only [R.gap_log hp (P.stamp_pos _),R.peak_log hp,
    P.single_change (Nat.lt_of_succ_lt hm.inside) hi,L_le (R.subpos i) (Nat.sub_le _ _)]

lemma jump_small (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι} (hi : P.closings n = {i}) :
    2 * P.jump n i < P.stamp n := by
  apply (L_lt_iff (mul_pos (by decide) (P.jump_pos hm i)) (P.stamp_pos _)).mp
  rw [L_mul (by decide) (P.jump_pos hm i)]
  linarith only [P.jump_log hm hi, P.regular_next (Nat.lt_of_succ_lt hm.inside) hm.now hm.later,
    P.regular_height hm.now, P.previous_cap B hm hi,L_two,L_le_self R.size_pos,
    R.U_reserve (P.stamp n),budget_nn, L_nn R.h_pos,Nat.cast_nonneg (α := ℝ) R.size]

lemma linkage (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι} (hi : P.closings n = {i}) :
    Exchange (P.stamp n) (R.y i) (R.A (P.stamp n)) (R.B (P.stamp n))
      (R.A (P.stamp (n+1))) (R.B (P.stamp (n+1))) (R.q i * (R.q i - 1)) := by
  have h := Nat.lt_of_succ_lt hm.inside
  have he := P.closing_earlier B hm hi
  constructor
  · rw [P.change_A h hi he]
    exact (show R.A (P.stamp n) * P.stamp n * (R.y i - 1) +
      R.A (P.stamp n) * P.stamp n = _ by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ R.y i from R.y_pos i)])
  · rw [P.change_B h hi he, ← add_mul, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (show 1 ≤ P.stamp n from P.stamp_pos n)]

lemma cofactor (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι} (hi : P.closings n = {i}) :
    ∃ z : ℕ, 1 ≤ z ∧ R.q i - 1 ≤ z + 1 ∧ R.y i = P.stamp n * (z + 1) + 1 := by
  obtain ⟨l,hl⟩ := P.feeds B hm hi
  have hl0 : 0 < l := Nat.pos_of_mul_pos_left (hl ▸ R.s_pos i : 0 < P.stamp n * l)
  have ht : R.q i - 1 ≤ l * (R.q i - 1) := Nat.le_mul_of_pos_left _ hl0
  have hq := R.q3 i
  refine ⟨l * (R.q i - 1) - 1, by omega, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega),← R.s_mul,hl,mul_assoc]

lemma sign_at (B : BInput) {n : ℕ} (hm : P.Middle n) : R.A (P.stamp n) < R.B (P.stamp n) := by
  obtain ⟨i,hi⟩ := P.regular_one hm.now
  obtain ⟨z,hz,_,hy⟩ := P.cofactor B hm hi
  have h := P.jump_small B hm hi
  apply (P.linkage B hm hi).increasing (R.B_pos _) (P.stamp_pos _)
  · rw [hy]
    linarith only [Nat.mul_le_mul_left (P.stamp n) hz]
  · have hh : R.A (P.stamp (n+1)) ≤ R.B (P.stamp (n+1)) + R.gap (P.stamp (n+1)) := by
      unfold gap peak
      omega
    have h1 := Nat.mul_le_mul_right (R.q i * (R.q i - 1)) hh
    rw [add_mul] at h1
    unfold jump at h
    omega

end Genuine

end OPN.Table
