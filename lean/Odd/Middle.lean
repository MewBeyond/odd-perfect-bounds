import Odd.Scale

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

structure Middle (n : ℕ) : Prop where
  positive : 0 < n
  inside : n + 1 < R.size
  prev : P.regular (n-1)
  now : P.regular n
  later : P.regular (n+1)

lemma regular_one {n : ℕ} (h : P.regular n) : ∃ i, P.closings n = {i} := by
  apply card_eq_one.mp
  exact_mod_cast (show ((P.closings n).card:ℝ) = 1 from h.1)

lemma single_change {n : ℕ} (hn : n < R.size) {i : ι} (hi : P.closings n = {i}) :
    R.H (P.stamp (n+1)) = R.H (P.stamp n) + L (P.stamp n) +
      L (R.y i) - 2 * L (R.q i) := by
  rw [P.H_step hn,hi,sum_singleton,w,add_sub_assoc]

lemma middle_length (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι}
    (hi : P.closings n = {i}) : 2 ≤ R.a i := by
  have hn := hm.inside
  have h : n < R.size := by omega
  by_contra! e
  have h1 : R.a i = 1 := by have := R.a1 i; omega
  have w0 : R.w i = 0 := by
    rw [w,y,L_pow,h1]
    push_cast
    ring
  have z := P.H_step h
  rw [hi,sum_singleton,w0] at z
  have z1 := R.open_height (P.stamp_pending hn) (P.stamp_pos _)
  linarith only [P.regular_next h hm.now hm.later, P.regular_height hm.now, z1,
    P.regular_hi B h hm.now,P.open_upper B h,z,R.U_pos (P.stamp n)]

lemma closing_earlier (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι}
    (hi : P.closings n = {i}) : R.q i < P.stamp n := by
  have hh : i ∈ P.closings n := hi.symm ▸ mem_singleton_self i
  have h := Nat.lt_of_succ_lt hm.inside
  refine (P.closing_before h hh).lt_of_ne ?_
  intro he
  have hg : (3:ℝ) ≤ ↑(R.a i + 1) := by
    exact_mod_cast (show 3 ≤ R.a i + 1 by have := P.middle_length B hm hi; omega)
  have e := P.close_upper B h hh
  rw [y,L_pow,he] at e
  linarith only [P.regular_speed hm.now,R.U_pos (P.stamp n),e,
    mul_le_mul_of_nonneg_right hg (L_nn (P.stamp_pos n))]

lemma preceding {n : ℕ} (hm : P.Middle n) {i : ι}
    (hq : R.q i < P.stamp n) : R.q i ≤ P.stamp (n-1) := by
  have hn := hm.inside
  have e := hm.positive
  apply P.stamp_le (by omega)
  rwa [Nat.sub_add_cancel e]

lemma previous_logs (B : BInput) {n : ℕ} (hm : P.Middle n) :
    0.66 * R.U (P.stamp n) ≤ L (P.stamp (n-1)) ∧
    L (P.stamp (n-1)) ≤ 0.671 * R.U (P.stamp n) ∧
    R.U (P.stamp (n-1)) ≤ 0.336 * R.U (P.stamp n) := by
  have h : n-1 < R.size := by have := hm.inside; omega
  have hl := P.regular_lo h hm.prev
  have hu := P.regular_hi B h hm.prev
  rw [Nat.sub_add_cancel hm.positive] at hl hu
  have hp := R.U_pos (P.stamp (n-1))
  refine ⟨?_,?_,?_⟩
  · linarith only [P.regular_speed hm.prev, hu,hp]
  · linarith only [P.open_upper B h, hl,hp]
  · linarith only [hl,hp]

lemma previous_cap (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι}
    (hi : P.closings n = {i}) : L (R.y i) ≤ 3.355 * R.U (P.stamp n) := by
  have hh : i ∈ P.closings n := hi.symm ▸ mem_singleton_self i
  have z := P.close_upper B (Nat.lt_of_succ_lt hm.inside) hh
  have hp := P.previous_logs B hm
  rcases (P.preceding hm (P.closing_earlier B hm hi)).lt_or_eq with he|he
  · linarith only [z, R.Lq_le he,R.S_le_U (P.stamp (n-1)),hp.2.2,R.U_pos (P.stamp n)]
  · rw [y,L_pow,he] at z ⊢
    have hn := L_nn (P.stamp_pos (n-1))
    have hq : R.a i + 1 ≤ 5 := by
      by_contra! h
      have ht : (6:ℝ) ≤ ↑(R.a i + 1) := by exact_mod_cast h
      linarith only [z,mul_le_mul_of_nonneg_right ht hn,hp.1,R.U_pos (P.stamp n)]
    have ht : (↑(R.a i + 1):ℝ) ≤ 5 := by exact_mod_cast hq
    linarith only [mul_le_mul_of_nonneg_right ht hn,hp.2.1]

lemma feeds (B : BInput) {n : ℕ} (hm : P.Middle n) {i : ι}
    (hi : P.closings n = {i}) : P.stamp n ∣ R.s i := by
  have hh : i ∈ P.closings n := hi.symm ▸ mem_singleton_self i
  have he := P.closing_earlier B hm hi
  have ha : R.a i ≠ 1 := by have := P.middle_length B hm hi; omega
  have t := (P.closed_mem.mp hh).1
  rw [close,if_neg ha] at t
  by_contra h
  have z := P.close_missing B (Nat.lt_of_succ_lt hm.inside) hh he h
  have q := L_le (R.pos i) (P.preceding hm he)
  linarith only [z,L_le (P.stamp_pos n) t,q,(P.previous_logs B hm).2.1,
    P.regular_speed hm.now,R.U_pos (P.stamp n)]

end Genuine

end OPN.Table
