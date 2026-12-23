import Odd.Gap
import Odd.Weights

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def label (e : ι × Bool) := if e.2 then R.close e.1 else R.q e.1

def extra (i : ι) : ℝ := ((R.a i:ℝ) - 1) / (R.a i + (1:ℝ))
def weight (e : ι × Bool) : ℝ := if e.2 then R.extra e.1 else 1

def waiting (t : ι → ℕ) : Finset (ι × Bool) :=
  univ.filter fun e => t e.1 ≤ R.label e ∧ (e.2 = false ∨ R.a e.1 ≠ 1)

lemma label_pos (e : ι × Bool) : 0 < R.label e := by
  unfold label
  split
  · exact (R.pos _).trans_le (R.q_le_close _)
  · exact R.pos _

lemma weight_min {e : ι × Bool} {t : ι → ℕ} (he : e ∈ R.waiting t) :
    1/3 ≤ R.weight e := by
  obtain ⟨i, _ | _⟩ := e
  · norm_num [weight]
  have h : R.a i ≠ 1 := by simpa [waiting] using (mem_filter.mp he).2.2
  have h2 : (2:ℝ) ≤ R.a i := by exact_mod_cast (show 2 ≤ R.a i by have := R.a1 i; omega)
  change 1/3 ≤ R.extra i
  rw [extra, le_div_iff₀ (by positivity)]
  linarith only [h2]

lemma extra_log (i : ι) : R.extra i * L (R.close i) + L (R.q i) = L (R.q i ^ R.a i) := by
  by_cases h : R.a i = 1
  · simp [extra,h]
  rw [close, if_neg h, y, L_pow, L_pow, Nat.cast_add, Nat.cast_one, extra]
  field_simp
  ring

lemma waiting_log (t : ι → ℕ) :
    L (R.paid t) + ∑ e ∈ R.waiting t, R.weight e * L (R.label e) = L R.value := by
  unfold paid waiting value
  rw [L_prod _ (fun i _ => R.cost_pos (t i) i), L_prod _ (fun i _ => pow_pos (R.pos i) (R.a i)),
    sum_filter, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  have h1 := R.q_le_close i
  simp only [label, weight, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, true_or,
    false_or, and_true, one_mul]
  by_cases hc : R.close i < t i
  · have hq := h1.trans_lt hc
    simp [cost, hc, not_le.mpr hc, not_le.mpr hq]
  rw [cost, if_neg hc]
  by_cases hq : R.q i < t i
  · have hne : R.a i ≠ 1 := by
      intro h
      exact hc (by simpa [close,h] using hq)
    rw [if_pos hq, if_pos ⟨le_of_not_gt hc,hne⟩, if_neg (not_le.mpr hq), add_zero]
    rw [add_comm, R.extra_log]
  · rw [if_neg hq,L_one,zero_add,if_pos (le_of_not_gt hq)]
    by_cases h : R.a i = 1
    · simp [h]
    rw [if_pos ⟨le_of_not_gt hc,h⟩, R.extra_log]

lemma tail_le_waiting (t : ι → ℕ) :
    R.lossSum t ≤ ∑ e ∈ R.waiting t, (1:ℝ) / R.label e := by
  unfold lossSum waiting
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool]
  have h1 := R.q_le_close i
  simp only [label, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, true_or,
    false_or, and_true, loss]
  by_cases hc : R.close i < t i
  · rw [if_pos hc]
    split_ifs <;> positivity
  rw [if_neg hc]
  by_cases hq : R.q i < t i
  · have hne : R.a i ≠ 1 := by
      intro h
      exact hc (by simpa [close,h] using hq)
    rw [if_pos hq, if_pos ⟨le_of_not_gt hc,hne⟩, if_neg (not_le.mpr hq), add_zero]
  · rw [if_neg hq, if_pos (le_of_not_gt hq)]
    exact le_add_of_nonneg_left (by split <;> positivity)

lemma initial_cost : R.paid 0 = 1 := by simp [paid,cost]

lemma initial_factor :
    ∏ e ∈ R.waiting 0, (1 + R.weight e) = ∏ i, (4 * R.a i / (R.a i + (1:ℝ))) := by
  unfold waiting
  rw [prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  by_cases h : R.a i = 1
  · norm_num [weight,extra,h]
  · simp [weight,extra,h]
    field_simp
    ring

end OPN.Table
