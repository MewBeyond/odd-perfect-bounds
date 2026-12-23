import Odd.Descent
import Odd.Transition

open Finset
noncomputable section
namespace OPN.Meet

variable {n q x : ℕ} {S : Finset ℕ}

def quiet (δ : ℝ) (n : ℕ) (S : Finset ℕ) :=
  n.primeFactors.filter fun x =>
    leakage S x (n.factorization x) ≤ ((1-δ) * ((n.factorization x:ℝ)+1) - 2) * L x

def stops (δ : ℝ) (n q : ℕ) (S : Finset ℕ) :=
  insert q (critical n q ∪ quiet δ n S)

def paid (δ : ℝ) (n : ℕ) (S : Finset ℕ) :=
  n.primeFactors.filter fun x => δ * massAt n x < bill n S x

def active (δ : ℝ) (n q : ℕ) (S : Finset ℕ) :=
  (n.primeFactors \ stops δ n q S) \ paid δ n S

lemma paid_subset (δ : ℝ) (n : ℕ) (S : Finset ℕ) : paid δ n S ⊆ n.primeFactors := filter_subset ..

lemma paid_empty {δ : ℝ} (hd : 0 ≤ δ) (n : ℕ) : paid δ n (shared n) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have a := (mem_filter.mp hx).2
  rw [bill_zero] at a
  exact a.not_ge (mul_nonneg hd (mass_nn ..))

lemma stop_count (V : VInput) {b δ : ℝ} (hd : 0 < δ) (hb : 1 < b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n q : ℕ) (S : Finset ℕ),
    ((stops δ n q S).card:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,ha,j⟩ := count_leaky V hd hb
  refine ⟨2+A,by linarith,fun n q S => ?_⟩
  have h := j S (quiet δ n S) (fun x => n.factorization x)
    fun _ hx => ⟨row_prime (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have u : (stops δ n q S).card ≤ (quiet δ n S).card + 2 := by
    refine (card_insert_le ..).trans ?_
    have := card_union_le (critical n q) (quiet δ n S)
    have := critical_size n q
    omega
  have z : ((stops δ n q S).card:ℝ) ≤ (quiet δ n S).card + 2 := by exact_mod_cast u
  linarith only [h,z,one_le_pow₀ (n := S.card) hb.le]

lemma paid_mass {δ : ℝ} (n : ℕ) (S : Finset ℕ) :
    δ * ∑ x ∈ paid δ n S, massAt n x ≤ 2 * multiplicityCost n S := by
  rw [mul_sum]
  exact (sum_le_sum fun _ hx => (mem_filter.mp hx).2.le).trans
    ((sum_le_sum_of_subset_of_nonneg (paid_subset δ n S)
      (fun _ _ _ => bill_nn ..)).trans (total_bill ..))

lemma ordinary {δ : ℝ} (h : x ∈ active δ n q S) : x ∈ n.primeFactors.erase q := by
  obtain ⟨hx,h0⟩ := mem_sdiff.mp (mem_sdiff.mp h).1
  exact mem_erase.mpr ⟨fun he => h0 (mem_insert.mpr (.inl he)),hx⟩

lemma open_row {δ : ℝ} (H : opn n) (hq : special n q) (h : x ∈ active δ n q S) :
    ((1-δ) * ((n.factorization x:ℝ)+1) - 2) * L x <
      δ * massAt n x + weightOf (direct n q S x) := by
  obtain ⟨g,hb⟩ := mem_sdiff.mp h
  obtain ⟨hx,h0⟩ := mem_sdiff.mp g
  have hc : x ∉ critical n q := fun e => h0 (mem_insert_of_mem (mem_union_left _ e))
  have hl : x ∉ quiet δ n S := fun e => h0 (mem_insert_of_mem (mem_union_right _ e))
  have a := lt_of_not_ge fun e => hl (mem_filter.mpr ⟨hx,e⟩)
  have b := le_of_not_gt fun e => hb (mem_filter.mpr ⟨hx,e⟩)
  exact a.trans_le ((allocation H hq (ordinary h) hc S).trans (add_le_add_right b _))

end OPN.Meet
