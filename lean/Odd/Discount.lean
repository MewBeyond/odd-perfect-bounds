import Odd.Influence

open Finset
noncomputable section
namespace OPN.Forest

variable (T : Forest) {ρ c : ℝ} {G E : Finset ℕ} {f v : ℕ → ℝ}

lemma pass_residue (hr : 0 ≤ ρ) {x : ℕ}
    (h0 : ∀ y ∈ T.kids x, 0 ≤ v y)
    (hv : 0 ≤ v x) (down : ∀ y ∈ T.kids x, v y ≤ v x)
    (p : f x * v x ≤ ρ * ∑ y ∈ T.kids x, f y * v y) :
    T.residue G ρ f v x ≤ ρ * ∑ y ∈ T.kids x, T.residue G ρ f v y := by
  rcases le_total (f x) (T.influence G ρ x) with h|h
  · rw [residue,max_eq_left (sub_nonpos.mpr h),zero_mul]
    exact mul_nonneg hr (sum_nonneg fun y hy => mul_nonneg (le_max_left ..) (h0 y hy))
  rw [residue,max_eq_right (sub_nonneg.mpr h),sub_mul]
  have u := mul_le_mul_of_nonneg_right (T.from_child G ρ x) hv
  rw [mul_assoc, sum_mul] at u
  have g : ρ * ∑ y ∈ T.kids x, f y * v y ≤
      ρ * ∑ y ∈ T.kids x, (T.residue G ρ f v y + T.influence G ρ y * v x) := by
    apply mul_le_mul_of_nonneg_left _ hr
    apply sum_le_sum
    intro y hy
    have h1 := mul_le_mul_of_nonneg_left (down y hy) (T.influence_nn G hr y)
    by_cases hu : f y ≤ T.influence G ρ y
    · rw [residue,max_eq_left (sub_nonpos.mpr hu),zero_mul,zero_add]
      exact (mul_le_mul_of_nonneg_right hu (h0 y hy)).trans h1
    · rw [residue,max_eq_right (sub_nonneg.mpr (not_le.mp hu).le)]
      linarith only [h1]
  rw [sum_add_distrib] at g
  linarith only [u,p,g]

def toll (ρ c : ℝ) := 2 / (c*(1-ρ))

lemma toll_pos (hu : ρ < 1) (hc : 0 < c) : 0 < toll ρ c :=
  div_pos (by norm_num) (mul_pos hc (sub_pos.mpr hu))

lemma discounted (hr : 0 ≤ ρ) (hu : ρ < 1) (hc : 0 < c)
    (he : E ⊆ T.nodes)
    (hf : ∀ x ∈ T.nodes, c ≤ f x ∧ f x ≤ 1)
    (hv : ∀ x ∈ T.nodes, 0 ≤ v x)
    (down : ∀ x ∈ T.nodes, ∀ y ∈ T.kids x, v y ≤ v x)
    (p : ∀ x ∈ T.nodes, x ∉ G → x ∉ E →
      f x * v x ≤ ρ * ∑ y ∈ T.kids x, f y * v y) :
    ∑ x ∈ T.nodes \ T.zone G ρ c, v x ≤ toll ρ c * ∑ i ∈ E, v i := by
  have h (x) (hx : x ∈ T.nodes) := T.residue_bound G hr f v (hv x hx) (hf x hx).2
  have q := T.contract (v := T.residue G ρ f v) hr (fun i hi => (h i hi).1) E he (by
    intro x hx hn
    by_cases g : x ∈ G
    · have e := (hf x hx).2.trans (T.source_cost G hr g)
      rw [residue,max_eq_left (sub_nonpos.mpr e),zero_mul]
      exact mul_nonneg hr (sum_nonneg fun y hy => (h _ (T.inside x hx hy)).1)
    exact T.pass_residue hr (fun y hy => hv y (T.inside x hx hy)) (hv _ hx)
      (down x hx) (p x hx g hn))
  have a : c/2 * ∑ x ∈ T.nodes \ T.zone G ρ c, v x ≤
      ∑ x ∈ T.nodes, T.residue G ρ f v x := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun _ hx _ => (h _ hx).1)
    intro x hx
    obtain ⟨hx,e⟩ := mem_sdiff.mp hx
    have z := lt_of_not_ge fun hz => e (mem_filter.mpr ⟨hx,hz⟩)
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [z,(hf x hx).1] :
      c/2 ≤ f x - T.influence G ρ x) (le_max_right ..)) (hv x hx)
  have b := q.trans (sum_le_sum fun x hx => (h x (he hx)).2)
  have d := sub_pos.mpr hu
  rw [toll,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a d.le,b]

lemma count_nodes (hr : 0 ≤ ρ) (hu : ρ < 1) (hc : 0 < c)
    (he : E ⊆ T.nodes)
    (hf : ∀ x ∈ T.nodes, c ≤ f x ∧ f x ≤ 1)
    (hv : ∀ x ∈ T.nodes, 0 < v x)
    (down : ∀ x ∈ T.nodes, ∀ y ∈ T.kids x, v y ≤ v x)
    (p : ∀ x ∈ T.nodes, x ∉ G → x ∉ E →
      f x * v x ≤ ρ * ∑ y ∈ T.kids x, f y * v y) :
    (T.nodes.card:ℝ) ≤ toll ρ c * ((G.card:ℝ) + E.card) := by
  have q := T.discounted (v := fun _ => 1) (G := G) hr hu hc he hf
    (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl) (by
      intro x hx hg hn
      simp only [mul_one]
      apply (mul_le_mul_iff_left₀ (hv x hx)).mp
      rw [mul_assoc, sum_mul]
      apply (p x hx hg hn).trans
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (down x hx y hy)
          (hc.le.trans (hf y (T.inside x hx hy)).1)) hr)
  simp only [sum_const,nsmul_eq_mul,mul_one] at q
  have e : ((T.nodes \ T.zone G ρ c).card:ℝ) + (T.zone G ρ c).card = T.nodes.card := by
    rw [← Nat.cast_add,card_sdiff_add_card_eq_card (show T.zone G ρ c ⊆ T.nodes from filter_subset ..)]
  rw [← e,add_comm,mul_add]
  exact add_le_add (T.zone_bound G hr hu hc) q

end OPN.Forest
