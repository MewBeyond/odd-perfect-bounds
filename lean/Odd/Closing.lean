import Odd.Changes

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

lemma close_bound (B : BInput) {t : ℕ} {i : ι} (hq : R.q i < t)
    (hs : ∀ p : ℕ, p.Prime → p ∣ R.s i → p ∣ R.h * R.roots t) :
    L (R.y i) ≤ budget + (1+eps) * (L R.h + R.S t + L (R.q i)) := by
  have hp := mul_pos R.h_pos (R.roots_pos t)
  have he : 1 + R.s i * (R.q i - 1) = R.y i := by rw [add_comm, R.s_mul]
  have z := B.sum Nat.one_pos (mul_pos (R.s_pos i) (R.subpos i)) he
    (mul_pos hp (R.subpos i)) (by
      intro p hp hd
      rcases hp.dvd_mul.mp hd with g|g
      · rcases hp.dvd_mul.mp g with h|h
        · exact dvd_mul_of_dvd_left (hs _ hp h) _
        · exact dvd_mul_of_dvd_right h _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        ((hp.dvd_of_dvd_pow g).trans (R.dvd_roots hq)) _) _)
  rw [L_one, zero_add, L_mul hp (R.subpos i), L_mul R.h_pos (R.roots_pos t)] at z
  unfold eps at z
  unfold eps S
  linarith only [z,L_le (R.subpos i) (Nat.sub_le _ _)]

lemma closing_before {n : ℕ} (h : n < R.size) {i : ι} (hi : i ∈ P.closings n) :
    R.q i ≤ P.stamp n :=
  P.stamp_le h ((R.q_le_close i).trans_lt (P.closed_mem.mp hi).2)

lemma close_raw (B : BInput) {n : ℕ} (h : n < R.size) {i : ι} (hi : i ∈ P.closings n) :
    L (R.y i) ≤ budget + (1+eps) * (L R.h + (R.S (P.stamp n) + L (P.stamp n)) +
      L (R.q i)) := by
  rw [← P.S_step h]
  have ht := (P.closed_mem.mp hi).2
  exact close_bound B ((R.q_le_close i).trans_lt ht) (fun _ hp hd => P.closed _ hp hd ht)

lemma close_missing (B : BInput) {n : ℕ} (h : n < R.size) {i : ι} (hi : i ∈ P.closings n)
    (hq : R.q i < P.stamp n) (hne : ¬ P.stamp n ∣ R.s i) :
    L (R.y i) ≤ 1.001 * R.U (P.stamp n) + L (R.q i) := by
  have g := close_bound B hq (by
    intro p hp hd
    rcases P.supply hp hd with h0|⟨j,hj⟩
    · exact dvd_mul_of_dvd_left h0 _
    have hl : R.q j < P.stamp n := by
      rw [hj]
      have hu := (R.prime_s_le_close hp i hd).trans_lt (P.closed_mem.mp hi).2
      have := P.stamp_le (j := j) h (hj ▸ hu : R.q j < P.stamp (n+1))
      rw [hj] at this
      exact this.lt_of_ne (by intro e; exact hne (e ▸ hd))
    rw [← hj]
    exact dvd_mul_of_dvd_right (R.dvd_roots hl) _)
  unfold eps at g
  linarith only [g,R.Lq_le hq,R.S_le_U (P.stamp n), R.U_reserve (P.stamp n),
    budget_nn,L_nn R.h_pos,Nat.cast_nonneg (α := ℝ) R.size]

lemma open_upper (B : BInput) {n : ℕ} (h : n < R.size) :
    L (P.stamp n) ≤ 2 * R.U (P.stamp n) :=
  P.open_abc B (P.stamp_pending h) (P.stamp_pos _)

lemma close_upper (B : BInput) {n : ℕ} (h : n < R.size) {i : ι} (hi : i ∈ P.closings n) :
    L (R.y i) ≤ 3.001 * R.U (P.stamp n) + L (R.q i) := by
  have g := P.close_raw B h hi
  unfold eps at g
  linarith only [g,L_le (R.pos i) (P.closing_before h hi), P.open_upper B h,
    R.S_le_U (P.stamp n), R.U_reserve (P.stamp n), budget_nn,L_nn R.h_pos,Nat.cast_nonneg (α := ℝ) R.size]

lemma w_upper (B : BInput) {n : ℕ} (h : n < R.size) {i : ι} (hi : i ∈ P.closings n) :
    R.w i ≤ 1.000001 * (R.U (P.stamp n) + L (P.stamp n)) := by
  have g := P.close_raw B h hi
  unfold eps at g
  unfold w
  linarith only [g, L_nn (R.pos i), L_nn (P.stamp_pos n), R.S_le_U (P.stamp n),
    R.U_reserve (P.stamp n), budget_nn,L_nn R.h_pos,Nat.cast_nonneg (α := ℝ) R.size]

end Genuine

end OPN.Table
