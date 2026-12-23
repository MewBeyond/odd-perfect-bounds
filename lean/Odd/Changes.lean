import Odd.Order

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def w (i : ι) := L (R.y i) - 2 * L (R.q i)

lemma w_nn (i : ι) : 0 ≤ R.w i := by
  have ha : (1:ℝ) ≤ R.a i := by exact_mod_cast R.a1 i
  unfold w y
  rw [L_pow, Nat.cast_add, Nat.cast_one]
  nlinarith only [ha,L_nn (R.pos i)]

def done (t : ℕ) := univ.filter fun i => R.close i < t

lemma H_split (t : ℕ) : R.H t = R.S t + ∑ i ∈ R.done t, R.w i := by
  unfold H S mass roots done
  have pos (i : ι) (_ : i ∈ (univ : Finset ι)) :
      0 < if R.q i < t then R.q i else 1 := by split; exact R.pos i; exact Nat.one_pos
  rw [L_prod _ (fun i _ => R.cost_pos t i), L_prod _ pos, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hc : R.close i < t
  · rw [cost, if_pos hc, if_pos ((R.q_le_close i).trans_lt hc), if_pos hc,
      w, y, L_pow, L_pow, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [cost, if_neg hc, add_zero]

variable {R}
namespace Genuine

variable (P : R.Genuine)

def closings (n : ℕ) := univ.filter fun i => P.stamp n ≤ R.close i ∧ R.close i < P.stamp (n+1)
def count (n : ℕ) : ℝ := (P.closings n).card

lemma closed_mem {n : ℕ} {i : ι} :
    i ∈ P.closings n ↔ P.stamp n ≤ R.close i ∧ R.close i < P.stamp (n+1) := by
  simp [closings]

open scoped Classical in
lemma done_step {n : ℕ} (h : n < R.size) :
    R.done (P.stamp (n+1)) = R.done (P.stamp n) ∪ P.closings n := by
  classical
  ext i
  simp only [done, mem_union, P.closed_mem, mem_filter, mem_univ, true_and]
  have := P.stamp_lt h
  omega

lemma done_disjoint (n : ℕ) : Disjoint (R.done (P.stamp n)) (P.closings n) := by
  rw [disjoint_left]
  exact fun _ hi he => (not_lt.mpr (P.closed_mem.mp he).1) (mem_filter.mp hi).2

lemma sum_count : ∑ n ∈ range R.size, P.count n = R.size := by
  classical
  let f := fun n => (((R.done (P.stamp n)).card:ℕ):ℝ)
  have h : ∑ n ∈ range R.size, P.count n = ∑ n ∈ range R.size, (f (n+1) - f n) := by
    apply sum_congr rfl
    intro n hn
    unfold count f
    rw [P.done_step (mem_range.mp hn), card_union_of_disjoint (P.done_disjoint n),
      Nat.cast_add]
    ring
  have endeq : R.done R.finish = univ :=
    filter_true_of_mem fun i _ => R.finish_gt i
  have beg : R.done (P.stamp 0) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun i hi =>
      (not_lt.mpr ((P.start i).trans (R.q_le_close i))) (mem_filter.mp hi).2
  rw [h, sum_range_sub]
  unfold f
  rw [P.stamp_end, endeq, beg, card_univ, card_empty, Nat.cast_zero, sub_zero]
  rfl

lemma S_step {n : ℕ} (h : n < R.size) :
    R.S (P.stamp (n+1)) = R.S (P.stamp n) + L (P.stamp n) := by
  classical
  have hpos (t : ℕ) (i : ι) (_ : i ∈ (univ : Finset ι)) :
      0 < if R.q i < t then R.q i else 1 := by split; exact R.pos i; exact Nat.one_pos
  have single : L (P.stamp n) = ∑ j, if j = P.idx n h then L (P.stamp n) else 0 := by simp
  unfold S roots
  rw [L_prod _ (hpos _), L_prod _ (hpos _), single, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : j = P.idx n h
  · subst j
    rw [if_pos rfl, ← P.stamp_q h, if_pos (P.stamp_lt h), if_neg (lt_irrefl _), L_one, zero_add]
  · rw [if_neg he, add_zero]
    have eq : R.q j < P.stamp (n+1) ↔ R.q j < P.stamp n :=
      ⟨fun hj => lt_of_not_ge fun ht => he (P.only_new h hj ht),
       fun hj => hj.trans (P.stamp_lt h)⟩
    simp only [eq]

lemma H_step {n : ℕ} (h : n < R.size) :
    R.H (P.stamp (n+1)) = R.H (P.stamp n) + L (P.stamp n) + ∑ i ∈ P.closings n, R.w i := by
  classical
  rw [R.H_split, R.H_split (P.stamp n), P.S_step h, P.done_step h, sum_union (P.done_disjoint n)]
  ring

end Genuine

end OPN.Table
