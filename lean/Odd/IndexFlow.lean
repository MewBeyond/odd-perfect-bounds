import Odd.Split
import Odd.Parity

open Finset
noncomputable section
namespace OPN

def stripped (S : Finset ℕ) (n : ℕ) := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p

lemma stripped_pos (S : Finset ℕ) (n : ℕ) : 0 < stripped S n :=
  prod_pos fun _ hp => pow_pos (row_prime (mem_sdiff.mp hp).1).pos _

lemma stripped_log (S : Finset ℕ) {n : ℕ} (h : 0 < n) : L (stripped S n) = off S n := by
  rw [stripped,L_prod _ (fun _ hp => pow_pos (row_prime (mem_sdiff.mp hp).1).pos _),off_sum _ h]
  exact sum_congr rfl fun _ _ => L_pow _ _

lemma off_insert {n p : ℕ} (S : Finset ℕ) (h : 0 < n) (hp : ¬p ∣ n) :
    off (insert p S) n = off S n := by
  rw [off_sum _ h,off_sum _ h]
  have e : n.primeFactors \ insert p S = n.primeFactors \ S := by
    ext x
    by_cases t : x=p
    · subst x
      have a : p ∉ n.primeFactors := fun g => hp (row_dvd g)
      simp [a]
    simp [t]
  rw [e]

namespace opn

variable {n q : ℕ}

lemma exact_flow (H : opn n) (hq : q ∈ n.primeFactors) (S : Finset ℕ) :
    ∑ p ∈ n.primeFactors.erase q, off (insert q S) (geom p (n.factorization p)) =
      L (stripped S (componentIndex n q)) := by
  have aq : (powerPart n q).primeFactors ⊆ insert q S := by
    rw [powerPart,Nat.primeFactors_pow _ (row_pos hq).ne',(row_prime hq).primeFactors]
    exact singleton_subset_iff.mpr (mem_insert_self ..)
  have hu := H.index_pos hq
  rw [stripped_log _ hu,← off_prod _ _ (f := fun p => geom p (n.factorization p))
    (fun _ _ => geom_pos _ _),rest_sums hq,← H.pay hq,off_mul _ (power_pos hq) hu,
    off_zero (power_pos hq) aq,zero_add,off_insert S hu (H.index_avoids hq)]

lemma limited_flow (H : opn n) (hq : q ∈ n.primeFactors) (S X : Finset ℕ)
    (hX : X ⊆ n.primeFactors.erase q) :
    ∑ p ∈ X, off (insert q S) (geom p (n.factorization p)) ≤
      L (stripped S (componentIndex n q)) := by
  rw [← H.exact_flow hq S]
  exact sum_le_sum_of_subset_of_nonneg hX (fun _ _ _ => off_nn _ (geom_pos _ _))

end opn

end OPN
