import Odd.Forest

open Finset
noncomputable section
namespace OPN.Forest

variable (T : Forest) {ρ : ℝ} (G : Finset ℕ)

lemma influence_nn (hr : 0 ≤ ρ) (x : ℕ) : 0 ≤ T.influence G ρ x := by
  have h (n : ℕ) : ∀ i, 0 ≤ T.approximation G ρ n i := by
    induction n with
    | zero => intro i; exact le_rfl
    | succ n ih =>
      intro i
      rw [approx_step]
      exact add_nonneg (by split <;> norm_num) (mul_nonneg hr (sum_nonneg fun i _ => ih i))
  exact h _ _

lemma from_child (ρ : ℝ) (x : ℕ) :
    ρ * ∑ y ∈ T.kids x, T.influence G ρ y ≤ T.influence G ρ x := by
  rw [T.influence_eq G ρ x]
  exact le_add_of_nonneg_left (by split <;> norm_num)

lemma source_cost (hr : 0 ≤ ρ) {x : ℕ} (hx : x ∈ G) : 1 ≤ T.influence G ρ x := by
  rw [T.influence_eq G ρ x,if_pos hx]
  exact le_add_of_nonneg_right (mul_nonneg hr (sum_nonneg fun i _ => T.influence_nn G hr i))

lemma total_influence (hr : 0 ≤ ρ) :
    (1-ρ) * ∑ x ∈ T.nodes, T.influence G ρ x ≤ G.card := by
  have h := sum_congr (s₁ := T.nodes) rfl (fun x _ => T.influence_eq G ρ x)
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,← mul_sum] at h
  have e := T.aggregate (v := T.influence G ρ) fun x _ => T.influence_nn G hr x
  have k := Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (inter_subset_right (s₁ := T.nodes) (s₂ := G)))
  linarith only [h,k,mul_le_mul_of_nonneg_left e hr]

def zone (ρ c : ℝ) := T.nodes.filter fun x => c/2 ≤ T.influence G ρ x

lemma zone_bound (hr : 0 ≤ ρ) (hu : ρ < 1) {c : ℝ} (hc : 0 < c) :
    ((T.zone G ρ c).card:ℝ) ≤ (2/(c*(1-ρ))) * G.card := by
  have h : ∑ _ ∈ T.zone G ρ c, c/2 ≤ ∑ i ∈ T.nodes, T.influence G ρ i :=
    (sum_le_sum (fun i hi => (mem_filter.mp hi).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => T.influence_nn G hr _)
  rw [sum_const,nsmul_eq_mul] at h
  have hp := sub_pos.mpr hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [T.total_influence G hr,mul_le_mul_of_nonneg_left h hp.le]

def residue (ρ : ℝ) (f v : ℕ → ℝ) (x : ℕ) :=
  max 0 (f x - T.influence G ρ x) * v x

lemma residue_bound (hr : 0 ≤ ρ) (f v : ℕ → ℝ) {x : ℕ}
    (hx : 0 ≤ v x) (hf : f x ≤ 1) :
    0 ≤ T.residue G ρ f v x ∧ T.residue G ρ f v x ≤ v x := by
  unfold residue
  refine ⟨mul_nonneg (le_max_left ..) hx,mul_le_of_le_one_left hx (max_le zero_le_one ?_)⟩
  exact (sub_le_self _ (T.influence_nn G hr x)).trans hf

end OPN.Forest
