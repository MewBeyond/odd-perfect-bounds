import Odd.Opening
import Mathlib.Data.Fintype.EquivFin

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def rank (i : ι) := (univ.filter fun j => R.q j < R.q i).card

lemma rank_lt (i : ι) : R.rank i < R.size := by
  rw [size, ← card_univ]
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => (lt_irrefl _ (mem_filter.mp (h (mem_univ i))).2)⟩

lemma rank_strict {i j : ι} (h : R.q i < R.q j) : R.rank i < R.rank j := by
  refine card_lt_card ⟨?_,?_⟩
  · intro l hl
    exact mem_filter.mpr ⟨mem_univ l,lt_trans (mem_filter.mp hl).2 h⟩
  · intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,h⟩))).2

def finish := (∑ i, R.close i) + 1

lemma finish_gt (i : ι) : R.close i < R.finish :=
  Nat.lt_succ_of_le (single_le_sum (fun j _ => zero_le (R.close j)) (mem_univ i))

lemma last_mass : R.mass R.finish = R.value :=
  prod_congr rfl fun i _ => if_pos (R.finish_gt i)

variable {R}

namespace Genuine

variable (P : R.Genuine)

def order : ι ≃ Fin R.size :=
  Equiv.ofBijective (fun i => ⟨R.rank i,R.rank_lt i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j e
      have he : R.rank i = R.rank j := congrArg Fin.val e
      apply P.inj
      exact le_antisymm (le_of_not_gt fun h => (R.rank_strict h).ne he.symm)
        (le_of_not_gt fun h => (R.rank_strict h).ne he),
      by rw [Fintype.card_fin]; rfl⟩)

def idx (n : ℕ) (h : n < R.size) := P.order.symm ⟨n,h⟩

lemma rank_idx {n : ℕ} (h : n < R.size) : R.rank (P.idx n h) = n :=
  congrArg Fin.val (P.order.apply_symm_apply ⟨n,h⟩)

def stamp (n : ℕ) := if h : n < R.size then R.q (P.idx n h) else R.finish

lemma stamp_q {n : ℕ} (h : n < R.size) : P.stamp n = R.q (P.idx n h) :=
  dif_pos h

lemma stamp_end : P.stamp R.size = R.finish := dif_neg (lt_irrefl _)

lemma stamp_pos (n : ℕ) : 0 < P.stamp n := by
  unfold stamp
  split
  · exact R.pos _
  · exact Nat.succ_pos _

lemma stamp_pending {n : ℕ} (h : n < R.size) : R.pending (P.stamp n) :=
  P.stamp_q h ▸ R.at_q _

lemma before (j : ι) (n : ℕ) : R.q j < P.stamp n ↔ R.rank j < n := by
  by_cases h : n < R.size
  · rw [P.stamp_q h]
    constructor
    · intro ht
      exact (R.rank_strict ht).trans_eq (P.rank_idx h)
    · intro ht
      rcases lt_trichotomy (R.q j) (R.q (P.idx n h)) with t|t|t
      · exact t
      · rw [P.inj t, P.rank_idx h] at ht
        exact absurd ht (lt_irrefl _)
      · have := R.rank_strict t
        rw [P.rank_idx h] at this
        omega
  · rw [stamp,dif_neg h]
    exact iff_of_true ((R.q_le_close j).trans_lt (R.finish_gt j))
      ((R.rank_lt j).trans_le (le_of_not_gt h))

lemma stamp_lt {n : ℕ} (h : n < R.size) : P.stamp n < P.stamp (n+1) := by
  rw [P.stamp_q h, P.before, P.rank_idx h]
  exact Nat.lt_succ_self _

lemma only_new {n : ℕ} (h : n < R.size) {j : ι} (hj : R.q j < P.stamp (n+1))
    (h0 : P.stamp n ≤ R.q j) : j = P.idx n h := by
  rw [P.before] at hj
  have h1 := (P.before j n).not.mp (not_lt.mpr h0)
  apply P.order.injective
  apply Fin.ext
  change R.rank j = R.rank (P.idx n h)
  rw [P.rank_idx h]
  omega

lemma stamp_le {n : ℕ} (h : n < R.size) {j : ι} (hj : R.q j < P.stamp (n+1)) :
    R.q j ≤ P.stamp n := by
  rcases le_total (R.q j) (P.stamp n) with t|t
  · exact t
  · rw [P.only_new h hj t, P.stamp_q h]

lemma start (j : ι) : P.stamp 0 ≤ R.q j := le_of_not_gt fun g => Nat.not_lt_zero _ ((P.before j 0).mp g)

lemma start_S : R.S (P.stamp 0) = 0 := by
  unfold S roots
  rw [prod_eq_one (fun i _ => if_neg (not_lt.mpr (P.start i))), L_one]

lemma start_H : R.H (P.stamp 0) = 0 := by
  unfold H mass
  rw [prod_eq_one, L_one]
  intro i _
  simp only [cost, if_neg (not_lt.mpr (P.start i)),
    if_neg (not_lt.mpr ((P.start i).trans (R.q_le_close i)))]

end Genuine

end OPN.Table
