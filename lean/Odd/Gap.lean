import Odd.Loss

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

lemma one_sub_sum_le {α : Type*} (s : Finset α) (v : α → ℝ)
    (h : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∑ i ∈ s, v i ≤ ∏ i ∈ s, (1 - v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h i).2))
    nlinarith only [mul_nonneg (h i).1 (sum_nonneg (s := s) (fun j _ => (h j).1))]

lemma transfer {α : Type*} [Fintype α] (v : α → ℝ) (f g : α → ℕ)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, (f i:ℝ) * (1 - v i) ≤ g i) :
    (↑(∏ i, f i) : ℝ) * (1 - ∑ i, v i) ≤ ↑(∏ i, g i) := by
  refine (mul_le_mul_of_nonneg_left (one_sub_sum_le univ v hv) (by positivity :
    0 ≤ (↑(∏ i, f i):ℝ))).trans ?_
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
  exact prod_le_prod (fun i _ => mul_nonneg (by positivity) (sub_nonneg.mpr (hv i).2))
    (fun i _ => h i)

def lossSum (t : ι → ℕ) := ∑ i, R.loss (t i) i

lemma transfer_rows (t : ι → ℕ) :
    (R.numer t:ℝ) * (1 - R.lossSum t) ≤ R.denom t ∧
    (R.denom t:ℝ) * (1 - R.lossSum t) ≤ R.numer t := by
  let f := fun i => R.top (t i) i * R.q i ^ R.a i
  let g := fun i => R.s i * R.bot (t i) i
  have hf : (∏ i, f i) = R.numer t * R.value := prod_mul_distrib
  have hg : (∏ i, g i) = R.denom t * R.value := by
    unfold g denom
    rw [prod_mul_distrib, show (∏ i, R.s i) = R.h * R.value from R.balance, mul_right_comm]
  have hl := transfer (fun i => R.loss (t i) i) f g (fun i => R.loss_mem (t i) i)
    (fun i => (R.loss_ineq (t i) i).1)
  have hr := transfer (fun i => R.loss (t i) i) g f (fun i => R.loss_mem (t i) i)
    (fun i => (R.loss_ineq (t i) i).2)
  rw [hf, hg, Nat.cast_mul, Nat.cast_mul, mul_right_comm] at hl hr
  have p : (0:ℝ) < R.value := by exact_mod_cast R.value_pos
  exact ⟨(mul_le_mul_iff_left₀ p).mp hl, (mul_le_mul_iff_left₀ p).mp hr⟩

def larger (t : ι → ℕ) := max (R.numer t) (R.denom t)
def difference (t : ι → ℕ) := R.larger t - min (R.numer t) (R.denom t)

lemma larger_pos (t : ι → ℕ) : 0 < R.larger t :=
  (show 0 < R.numer t from prod_pos fun i _ => R.top_pos (t i) i).trans_le (le_max_left ..)
lemma larger_le {t : ι → ℕ} (ht : R.live t) : R.larger t ≤ R.h * R.paid t :=
  max_le (R.numer_lt ht).le (R.denom_le t)

lemma difference_pos {t : ι → ℕ} (ht : R.live t) : 0 < R.difference t := by
  have := R.difference_ne ht
  unfold difference larger
  omega

lemma difference_bound (t : ι → ℕ) : (R.difference t:ℝ) ≤ R.larger t * R.lossSum t := by
  have h := R.transfer_rows t
  unfold difference larger
  rcases le_total (R.numer t) (R.denom t) with e|e
  · rw [max_eq_right e, min_eq_left e, Nat.cast_sub e]
    linarith only [h.2]
  · rw [max_eq_left e, min_eq_right e, Nat.cast_sub e]
    linarith only [h.1]

lemma lossSum_lower {t : ι → ℕ} (ht : R.live t) : 1 ≤ (R.h:ℝ) * R.paid t * R.lossSum t := by
  have h : (1:ℝ) ≤ R.difference t := by exact_mod_cast show 1 ≤ R.difference t from R.difference_pos ht
  refine (h.trans (R.difference_bound t)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast R.larger_le ht)
    (sum_nonneg fun i _ => (R.loss_mem (t i) i).1)

def peak (t : ℕ) := max (R.A t) (R.B t)
def gap (t : ℕ) := R.peak t - min (R.A t) (R.B t)

lemma peak_pos (t : ℕ) : 0 < R.peak t := R.larger_pos (fun _ => t)
lemma peak_le {t : ℕ} (ht : R.pending t) : R.peak t ≤ R.h * R.mass t :=
  R.larger_le (t := fun _ => t) ht

lemma gap_pos {t : ℕ} (ht : R.pending t) : 0 < R.gap t := R.difference_pos (t := fun _ => t) ht

lemma gap_bound (t : ℕ) : (R.gap t:ℝ) ≤ R.peak t * R.tail t :=
  R.difference_bound (fun _ => t)

lemma gap_cap (t : ℕ) : R.gap t * t ≤ R.peak t * R.size := by
  have z : (R.gap t:ℝ) * t ≤ R.peak t * R.size := calc
    _ ≤ R.peak t * R.tail t * t := mul_le_mul_of_nonneg_right (R.gap_bound t) (by positivity)
    _ = R.peak t * ((t:ℝ) * R.tail t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (R.tail_cap t) (by positivity)
  exact_mod_cast z

end OPN.Table
