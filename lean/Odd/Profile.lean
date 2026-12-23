import Odd.Events

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def reserve (t : ι → ℕ) := L (R.paid t) + L R.h + 6

lemma reserve_min (t : ι → ℕ) : 6 ≤ R.reserve t := by
  unfold reserve
  linarith only [L_nn (R.paid_pos t), L_nn R.h_pos]

lemma reserve_gap {t : ι → ℕ} (ht : R.live t) :
    1 ≤ Real.exp (R.reserve t - 6) * ∑ e ∈ R.waiting t, (1:ℝ) / R.label e := by
  rw [reserve, add_sub_cancel_right, Real.exp_add, L_exp (R.paid_pos t), L_exp R.h_pos,
    mul_comm (R.paid t:ℝ)]
  exact (R.lossSum_lower ht).trans (mul_le_mul_of_nonneg_left (R.tail_le_waiting t) (by positivity))

lemma wait_anti {t u : ι → ℕ} (htu : t ≤ u) : R.waiting u ⊆ R.waiting t := by
  intro i hi
  obtain ⟨hi,ht,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,(htu i.1).trans ht,h⟩

lemma reserve_step [DecidableEq ι] {t : ι → ℕ} (ht : R.live t) :
    ∃ u, R.waiting u ⊂ R.waiting t ∧
      R.reserve u ≤ R.reserve t * ∏ e ∈ R.waiting t \ R.waiting u, (1 + R.weight e) := by
  obtain ⟨i,hi,hx⟩ := find_block (R.waiting t) R.label (fun j _ => R.label_pos j)
    (R.reserve_gap ht)
  let u (a : ι) := max (t a) (R.label i + 1)
  have sub := R.wait_anti (show t ≤ u from fun _ => le_max_left ..)
  have ni : i ∉ R.waiting u := fun h =>
    Nat.not_succ_le_self _ ((max_le_iff.mp (mem_filter.mp h).2.1).2)
  refine ⟨u, ⟨sub, fun h => ni (h hi)⟩, ?_⟩
  let block := R.waiting t \ R.waiting u
  have hb : block = (R.waiting t).filter (fun j => R.label j ≤ R.label i) := by
    ext j
    by_cases hj : j ∈ R.waiting t
    · have h := (mem_filter.mp hj).2.2
      have h' := (mem_filter.mp hj).2.1
      simp only [block, mem_sdiff, mem_filter, hj, true_and]
      simp [waiting,u,h,h',Nat.lt_succ_iff]
    · simp [block,hj]
  have hw : ∀ j ∈ block, 1/3 ≤ R.weight j :=
    fun j hj => R.weight_min (mem_sdiff.mp hj).1
  have hl (j) (hj : j ∈ block) : L (R.label j) ≤ R.reserve t + block.card - 1 := by
    rw [hb] at hj ⊢
    exact (L_le (R.label_pos j) (mem_filter.mp hj).2).trans hx
  refine le_trans ?_ (block_charge R.weight block R.label (R.reserve_min t) hw hl)
  have he := sum_sdiff sub (f := fun j => R.weight j * L (R.label j))
  unfold block reserve
  linarith only [he, R.waiting_log t, R.waiting_log u]

lemma profile_at (t : ι → ℕ) :
    L R.value + L R.h + 6 ≤ R.reserve t * ∏ e ∈ R.waiting t, (1 + R.weight e) := by
  classical
  by_cases ht : R.live t
  · obtain ⟨u,hu,hc⟩ := R.reserve_step ht
    refine (profile_at u).trans ?_
    rw [← prod_sdiff hu.1, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right hc
    exact prod_nonneg fun i hi => by linarith only [R.weight_min hi]
  · have hg : R.paid t = R.value := by
      refine prod_congr rfl fun i _ => ?_
      exact if_pos (lt_of_not_ge (fun h => ht ⟨i,h⟩))
    have he : R.waiting t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,b⟩ hi
      apply ht
      refine ⟨i, ((mem_filter.mp hi).2.1).trans ?_⟩
      cases b
      · exact R.q_le_close i
      · exact le_rfl
    rw [reserve,hg,he,prod_empty,mul_one]
termination_by (R.waiting t).card
decreasing_by exact card_lt_card hu

theorem profile :
    L R.value + L R.h + 6 ≤ (L R.h + 6) * ∏ i, (4 * R.a i / (R.a i + (1:ℝ))) := by
  have h := R.profile_at 0
  rwa [reserve, R.initial_cost, L_one, zero_add, R.initial_factor] at h

theorem profile_number {n h : ℕ} (hn : Odd n) (hh : 2 ≤ h)
    (eq : ArithmeticFunction.sigma 1 n = h * n) :
    L n + L h + 6 ≤ (L h + 6) *
      ∏ p ∈ n.primeFactors, (4 * n.factorization p / (n.factorization p + (1:ℝ))) := by
  have a := (ofNumber hn hh eq).profile
  rw [ofNumber_value] at a
  rw [prod_subtype n.primeFactors (fun _ => Iff.rfl)
    (fun p => (4 * n.factorization p / (n.factorization p + (1:ℝ))))]
  exact a

end OPN.Table
