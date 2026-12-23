import Odd.Column

open Finset
noncomputable section
namespace OPN.Meet

def multiplicityCost (n : ℕ) (S : Finset ℕ) :=
  ∑ p ∈ shared n \ S, (((suppliers n p).card:ℝ) - 1) * L p

def bill (n : ℕ) (S : Finset ℕ) (x : ℕ) :=
  weightOf ((shared n \ S).filter fun p => p ∈ (row n x).primeFactors)

lemma bill_nn (n : ℕ) (S : Finset ℕ) (x : ℕ) : 0 ≤ bill n S x := weight_nn _

lemma bill_zero (n x : ℕ) : bill n (shared n) x = 0 := by
  simp [bill,weightOf]

lemma degree_real {n p : ℕ} (hp : p ∈ shared n) : (2:ℝ) ≤ (suppliers n p).card := by
  exact_mod_cast (shared_iff ..).mp hp

lemma cost_nn (n : ℕ) (S : Finset ℕ) : 0 ≤ multiplicityCost n S := by
  refine sum_nonneg fun p hp => mul_nonneg ?_ (L_nonneg _)
  linarith only [degree_real (mem_sdiff.mp hp).1]

lemma cost_le (n : ℕ) (S : Finset ℕ) :
    multiplicityCost n S ≤ L (stripped S (overlap n)) := by
  rw [stripped_log _ (overlap_pos _),off_sum _ (overlap_pos _)]
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_right _ (L_nonneg _)
  rw [sub_le_iff_le_add]
  exact_mod_cast degree_max n p

lemma sum_bill (n : ℕ) (S : Finset ℕ) :
    ∑ x ∈ n.primeFactors, bill n S x =
      ∑ p ∈ shared n \ S, (suppliers n p).card * L p := by
  unfold bill weightOf suppliers
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul]

lemma total_bill (n : ℕ) (S : Finset ℕ) :
    ∑ x ∈ n.primeFactors, bill n S x ≤ 2 * multiplicityCost n S := by
  rw [sum_bill,multiplicityCost,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (L_nonneg _)
  linarith only [degree_real (mem_sdiff.mp hp).1]

def direct (n q : ℕ) (S : Finset ℕ) (x : ℕ) :=
  ((n.primeFactors.erase q) \ (shared n ∪ S)).filter fun y => y ∈ (row n x).primeFactors

lemma direct_mem {n q x y : ℕ} {S : Finset ℕ} (h : y ∈ direct n q S x) :
    y ∈ n.primeFactors.erase q ∧ y ∉ shared n ∧ y ∈ (row n x).primeFactors := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨h3,h4⟩ := mem_sdiff.mp h1
  exact ⟨h3,fun e => h4 (mem_union_left _ e),h2⟩

lemma direct_unique {n q x y z : ℕ} {S : Finset ℕ}
    (hx : x ∈ n.primeFactors) (hz : z ∈ n.primeFactors)
    (h : y ∈ direct n q S x) (g : y ∈ direct n q S z) : x = z :=
  card_le_one.mp (unique_supply (direct_mem h).2.1) _ (mem_filter.mpr ⟨hx,(direct_mem h).2.2⟩)
    _ (mem_filter.mpr ⟨hz,(direct_mem g).2.2⟩)

end OPN.Meet
