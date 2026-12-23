import Odd.Jump

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

lemma signed_gap (B : BInput) {n : ℕ} (hm : P.Middle n) :
    R.B (P.stamp n) = R.A (P.stamp n) + R.gap (P.stamp n) := by
  have := P.sign_at B hm
  unfold gap peak
  omega

lemma half_cap {n a : ℕ} (hm : P.Middle n) (ha : 0 < a)
    (hb : a ≤ 2 * R.peak (P.stamp n)) : L a ≤ 2.561 * R.U (P.stamp n) := by
  have h := L_le ha hb
  rw [L_mul (by decide) (R.peak_pos _)] at h
  linarith only [h, L_two, R.peak_log (P.stamp_pending (Nat.lt_of_succ_lt hm.inside)),
    P.regular_height hm.now, R.U_reserve (P.stamp n), budget_nn, L_nn R.h_pos,
    Nat.cast_nonneg (α := ℝ) R.size]

lemma short_carry (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι}
    (hi : P.closings n = {i}) {z c : ℕ} (hz : 1 ≤ z)
    (hy : R.y i = P.stamp n * (z+1) + 1)
    (H : Carry (P.stamp n) (R.y i) (R.A (P.stamp n)) (R.B (P.stamp n))
      (R.gap (P.stamp n)) (P.jump n i) z c) :
    c < P.stamp n ∧ z * P.jump n i < P.stamp n := by
  have g := H.small (R.A_pos _) (P.jump_small B hm hi)
  have hycap := P.half_cap hm (R.y_pos i) (g.1.trans
    (Nat.mul_le_mul_left 2 (le_max_left _ _)))
  have hcp : 0 < c * P.stamp n := by rw [← H.total]; exact Nat.add_pos_left (R.B_pos _) _
  have hc := Nat.pos_of_mul_pos_right hcp
  have hccap := P.half_cap hm hcp (g.2.trans
    (Nat.mul_le_mul_left 2 (le_max_right _ _)))
  rw [L_mul hc (P.stamp_pos n)] at hccap
  constructor
  · apply (L_lt_iff hc (P.stamp_pos _)).mp
    linarith only [hccap,P.regular_speed hm.now,R.U_pos (P.stamp n)]
  · have hyz : P.stamp n * z ≤ R.y i := by rw [hy,mul_add]; omega
    have hl := L_le (mul_pos (P.stamp_pos n) hz) hyz
    rw [L_mul (P.stamp_pos n) hz] at hl
    apply (L_lt_iff (mul_pos hz (P.jump_pos hm i)) (P.stamp_pos _)).mp
    rw [L_mul hz (P.jump_pos hm i)]
    linarith only [P.jump_log hm hi, P.regular_next (Nat.lt_of_succ_lt hm.inside) hm.now hm.later,
      P.regular_height hm.now,P.regular_speed hm.now,hycap,hl,L_le_self R.size_pos,
      R.U_reserve (P.stamp n),budget_nn, L_nn R.h_pos,Nat.cast_nonneg (α := ℝ) R.size]

lemma rigid (B : BInput) {n : ℕ} (hm : P.Middle n) (hn : P.Middle (n+1)) {i : ι}
    (hi : P.closings n = {i}) :
    R.gap (P.stamp (n+1)) ∣ R.B (P.stamp (n+1)) ∧
      (R.gap (P.stamp n) ∣ R.B (P.stamp n) → R.q i = 3) := by
  obtain ⟨z,hz,hq,hy⟩ := P.cofactor B hm hi
  have hr : R.B (P.stamp (n+1)) * (R.q i * (R.q i - 1)) =
      R.A (P.stamp (n+1)) * (R.q i * (R.q i - 1)) + P.jump n i := by
    rw [P.signed_gap B hn,add_mul,jump]
  obtain ⟨c,hc⟩ := (P.linkage B hm hi).carry (P.stamp_pos _) hy (P.signed_gap B hm) hr
  have h := P.short_carry B hm hi hz hy hc
  have hc' := hc.exact_residue h.1 h.2
  constructor
  · apply (Nat.mul_dvd_mul_iff_right (mul_pos (R.pos i) (R.subpos i))).mp
    rw [P.change_B (Nat.lt_of_succ_lt hm.inside) hi (P.closing_earlier B hm hi)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc'.2.2 _) _
  · intro hd
    have hgp := R.gap_pos (P.stamp_pending (Nat.lt_of_succ_lt hm.inside))
    have e := hc.forces_one hgp hd hc'.2.1
    have := R.q3 i
    omega

lemma double_rigid (B : BInput) {n : ℕ} (hm : P.Middle n) (hn : P.Middle (n+1))
    (ho : P.Middle (n+2)) {i : ι} (hi : P.closings (n+1) = {i}) : R.q i = 3 := by
  obtain ⟨j,hj⟩ := P.regular_one hm.now
  exact (P.rigid B hn ho hi).2 (P.rigid B hm hn hj).1

theorem no_six (B : BInput) {n : ℕ} (h : n+6 ≤ R.size)
    (e0 : P.regular n) (e1 : P.regular (n+1)) (e2 : P.regular (n+2))
    (e3 : P.regular (n+3)) (e4 : P.regular (n+4)) (e5 : P.regular (n+5)) : False := by
  have h1 : P.Middle (n+1) := ⟨by omega,by omega,e0,e1,e2⟩
  have h2 : P.Middle (n+2) := ⟨by omega,by omega,e1,e2,e3⟩
  have h3 : P.Middle (n+3) := ⟨by omega,by omega,e2,e3,e4⟩
  have h4 : P.Middle (n+4) := ⟨by omega,by omega,e3,e4,e5⟩
  obtain ⟨i,hi⟩ := P.regular_one e2
  obtain ⟨j,hj⟩ := P.regular_one e3
  have ij := P.inj ((P.double_rigid B h1 h2 h3 hi).trans (P.double_rigid B h2 h3 h4 hj).symm)
  subst j
  have u := (P.closed_mem (i := i) (n := n+2)).mp (by rw [hi]; simp)
  have v := (P.closed_mem (i := i) (n := n+3)).mp (by rw [hj]; simp)
  exact (not_lt.mpr v.1) u.2

end Genuine

end OPN.Table
