import Odd.Middle

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

lemma change_one {n : ℕ} (hn : n < R.size) {i : ι} (hi : P.closings n = {i})
    (he : R.q i < P.stamp n) (old newf : ι → ℕ) :
    let f := fun t j => if R.close j < t then newf j else if R.q j < t then old j else 1
    (∏ j, f (P.stamp (n+1)) j) * old i =
      (∏ j, f (P.stamp n) j) * old (P.idx n hn) * newf i := by
  classical
  intro f
  let a := P.idx n hn
  have hqa : R.q a = P.stamp n := (P.stamp_q hn).symm
  have nea : i ≠ a := by intro e; rw [e,hqa] at he; exact lt_irrefl _ he
  have step (j : ι) :
      f (P.stamp (n+1)) j * (if j = i then old i else 1) =
      f (P.stamp n) j * (if j = a then old a else 1) *
        (if j = i then newf i else 1) := by
    by_cases hji : j = i
    · subst j
      have b := P.closed_mem (n := n) (i := i) |>.mp (by rw [hi]; simp)
      simp only [f, if_pos b.2, if_neg (not_lt.mpr b.1), he,
        if_true, if_neg nea, mul_one, mul_comm]
    have hc : R.close j < P.stamp (n+1) ↔ R.close j < P.stamp n := by
      refine ⟨fun h => lt_of_not_ge fun h' => ?_, fun h => h.trans (P.stamp_lt hn)⟩
      have hj := P.closed_mem.mpr ⟨h',h⟩
      rw [hi] at hj
      exact hji (mem_singleton.mp hj)
    rw [if_neg hji, if_neg hji,mul_one,mul_one]
    by_cases hja : j = a
    · subst j
      have hc0 : ¬ R.close a < P.stamp n := not_lt.mpr (hqa ▸ R.q_le_close a)
      simp only [f, hc, if_neg hc0, hqa, if_pos (P.stamp_lt hn),
        if_neg (lt_irrefl _), if_true, one_mul]
    have hq : R.q j < P.stamp (n+1) ↔ R.q j < P.stamp n :=
      ⟨fun h => lt_of_not_ge fun h' => hja (P.only_new hn h h'),fun h => h.trans (P.stamp_lt hn)⟩
    simp only [f, hc,hq,if_neg hja,mul_one]
  have h := prod_congr (s₁ := univ) rfl (fun j _ => step j)
  simp only [prod_mul_distrib] at h
  simpa [a] using h

lemma change_A {n : ℕ} (hn : n < R.size) {i : ι} (hi : P.closings n = {i})
    (he : R.q i < P.stamp n) :
    R.A (P.stamp (n+1)) * (R.q i * (R.q i - 1)) =
      R.A (P.stamp n) * P.stamp n * (R.y i - 1) := by
  have g : R.A (P.stamp (n+1)) * R.q i =
      R.A (P.stamp n) * R.q (P.idx n hn) * R.s i := P.change_one hn hi he R.q R.s
  rw [← mul_assoc,g,← P.stamp_q hn,mul_assoc _ (R.s i),← R.s_mul i,Nat.add_sub_cancel]

lemma change_B {n : ℕ} (hn : n < R.size) {i : ι} (hi : P.closings n = {i})
    (he : R.q i < P.stamp n) :
    R.B (P.stamp (n+1)) * (R.q i * (R.q i - 1)) =
      R.B (P.stamp n) * (P.stamp n - 1) * R.y i := by
  have g : (∏ j, R.bot (P.stamp (n+1)) j) * (R.q i - 1) =
      (∏ j, R.bot (P.stamp n) j) * (R.q (P.idx n hn) - 1) * R.q i ^ R.a i :=
    P.change_one hn hi he (fun j => R.q j - 1) (fun j => R.q j ^ R.a j)
  rw [← P.stamp_q hn] at g
  unfold B y
  rw [mul_comm (R.q i) (R.q i - 1), pow_succ]
  rw [mul_assoc R.h, ← mul_assoc _ (R.q i - 1), g]
  ring

end Genuine

end OPN.Table
