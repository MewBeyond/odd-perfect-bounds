import Odd.VInput

open Finset
noncomputable section
namespace OPN

def weightOf (S : Finset ℕ) : ℝ := ∑ p ∈ S, L p
def outside (S : Finset ℕ) (z : ℕ) := weightOf ((contact z).primeFactors \ S)
def touch (S : Finset ℕ) (z : ℕ) := weightOf (S.filter fun p => p ∈ (contact z).primeFactors)
def clients (X : Finset ℕ) (p : ℕ) := X.filter (fun z => p ∈ (contact z).primeFactors)

lemma L_nonneg (n : ℕ) : 0 ≤ L n := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp [L]
  · exact L_nn h

lemma weight_nn (S : Finset ℕ) : 0 ≤ weightOf S := sum_nonneg fun p _ => L_nonneg p

lemma weight_le {S T : Finset ℕ} (h : S ⊆ T) : weightOf S ≤ weightOf T :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => L_nonneg p

lemma weight_union (S T : Finset ℕ) : weightOf (S ∪ T) ≤ weightOf S + weightOf T := by
  have h := weight_nn (S ∩ T)
  unfold weightOf at *
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right h

lemma touch_le (S : Finset ℕ) (z : ℕ) : touch S z ≤ weightOf S := weight_le (filter_subset ..)

lemma contact_pos {z : ℕ} (hz : 2 ≤ z) : 0 < contact z :=
  mul_pos (by omega) (by omega)

lemma touch_height (S : Finset ℕ) {z : ℕ} (hz : 2 ≤ z) : touch S z ≤ 2 * L z := by
  have g : touch S z ≤ L (rad (contact z)) := by
    rw [L_rad]
    exact weight_le (show (S.filter fun p => p ∈ (contact z).primeFactors) ⊆
      (contact z).primeFactors from fun _ hp => (mem_filter.mp hp).2)
  refine g.trans ((L_le_of_dvd (rad_pos _) (contact_pos hz) (rad_dvd _)).trans ?_)
  rw [contact,L_mul (by omega) (by omega), two_mul]
  exact add_le_add le_rfl (L_le (by omega) (Nat.sub_le _ _))

lemma tally (S X : Finset ℕ) :
    ∑ x ∈ X, touch S x = ∑ p ∈ S, (clients X p).card * L p := by
  unfold touch weightOf clients
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma erase_free {S : Finset ℕ} {p z : ℕ} (h : p ∉ (contact z).primeFactors) :
    outside (S.erase p) z = outside S z := by
  unfold outside
  congr 1
  ext r
  by_cases e : r = p
  · simp [e,h]
  · simp [e]

lemma out_union (S : Finset ℕ) {ι : Type*} (T : Finset ι) (z : ι → ℕ)
    (h : ∀ i, 2 ≤ z i) :
    weightOf ((∏ i ∈ T, contact (z i)).primeFactors \ S) ≤ ∑ i ∈ T, outside S (z i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [weightOf]
  | @insert i T hi ih =>
    have p := prod_pos (s := T) (fun j _ => contact_pos (h j))
    rw [prod_insert hi, Nat.primeFactors_mul (contact_pos (h i)).ne' p.ne',
      sum_insert hi, union_sdiff_distrib]
    exact (weight_union _ _).trans (add_le_add le_rfl ih)

lemma union_count (S : Finset ℕ) {ι : Type*} [Fintype ι] (z : ι → ℕ)
    (h : ∀ i, 2 ≤ z i) :
    L (rad (∏ i, contact (z i))) ≤ weightOf S + ∑ i, outside S (z i) := by
  rw [L_rad]
  let W := (∏ i, contact (z i)).primeFactors
  have sub : W ⊆ S ∪ (W \ S) := by
    intro p hp
    by_cases u : p ∈ S
    · exact mem_union_left _ u
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,u⟩)
  exact (weight_le sub).trans ((weight_union _ _).trans
    (add_le_add le_rfl (out_union S univ z h)))

end OPN
