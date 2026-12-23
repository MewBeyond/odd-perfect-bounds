import Odd.Packing

open Finset
noncomputable section
namespace OPN

/-- Multiplicities count in the complement of S. -/
def off (S : Finset ℕ) (n : ℕ) : ℝ := L n - ∑ p ∈ S, massAt n p

lemma mass_nn (n p : ℕ) : 0 ≤ massAt n p := by
  rcases Nat.eq_zero_or_pos p with h|h
  · simp [massAt,h,L]
  exact mul_nonneg (by positivity) (L_nn h)

lemma mass_all {n : ℕ} (hn : 0 < n) : ∑ p ∈ n.primeFactors, massAt n p = L n := by
  rw [sum_subtype n.primeFactors (fun _ => Iff.rfl)]
  exact mass_sum hn Subset.rfl

lemma on_inter (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ n.primeFactors ∩ S, massAt n p = ∑ p ∈ S, massAt n p := by
  apply sum_subset inter_subset_right
  intro i hi he
  have g : n.factorization i = 0 := by
    by_contra hg
    exact he (mem_inter.mpr ⟨Finsupp.mem_support_iff.mpr hg,hi⟩)
  simp [massAt,g]

lemma off_sum (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    off S n = ∑ p ∈ n.primeFactors \ S, massAt n p := by
  have e := sum_sdiff (f := massAt n) (inter_subset_left (s₁ := n.primeFactors) (s₂ := S))
  rw [on_inter,mass_all hn,sdiff_inter_self_left] at e
  unfold off
  linarith only [e]

lemma off_nn (S : Finset ℕ) {n : ℕ} (hn : 0 < n) : 0 ≤ off S n := by
  rw [off_sum S hn]
  exact sum_nonneg fun _ _ => mass_nn _ _

lemma off_zero {S : Finset ℕ} {n : ℕ} (hn : 0 < n) (h : n.primeFactors ⊆ S) :
    off S n = 0 := by rw [off_sum S hn,sdiff_eq_empty_iff_subset.mpr h,sum_empty]

lemma off_mul (S : Finset ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    off S (m*n) = off S m + off S n := by
  simp only [off,L_mul hm hn,massAt,Nat.factorization_mul hm.ne' hn.ne',Finsupp.add_apply,
    Nat.cast_add,add_mul,sum_add_distrib]
  ring

lemma off_prod {ι : Type*} (S : Finset ℕ) (T : Finset ι) {f : ι → ℕ}
    (h : ∀ i ∈ T, 0 < f i) :
    off S (∏ i ∈ T, f i) = ∑ i ∈ T, off S (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [off,L_one,massAt]
  | @insert i T hi ih =>
    have g : ∀ j ∈ T, 0 < f j := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,off_mul S (h i (mem_insert_self ..)) (prod_pos g), ih g]

lemma radical_split (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    L (rad n) ≤ height (n.primeFactors ∩ S) + off S n := by
  have e : ∑ p ∈ n.primeFactors \ S, L p ≤ off S n := by
    rw [off_sum S hn]
    exact sum_le_sum fun _ hp => mass_unit (mem_sdiff.mp hp).1
  have h := sum_sdiff (f := L) (inter_subset_left (s₁ := n.primeFactors) (s₂ := S))
  rw [sdiff_inter_self_left] at h
  unfold height primorial
  rw [L_rad,L_prod _ (fun i hi => (row_prime (mem_inter.mp hi).1).pos)]
  linarith only [e,h]

end OPN
