import Odd.OrderPrime
import Odd.Cardinality

open Finset
noncomputable section
namespace OPN

def sinks (n r : ℕ) := insert r (misses n r ∪ senders n r)

namespace opn

variable {n r : ℕ}

lemma sender_count (H : opn n) (hr : r.Prime) (h3 : 3 ≤ r) :
    (senders n r).card ≤ n.factorization r := by
  have g := sender_payment H.1.pos.ne' r
  rw [H.2] at g
  have co : r.Coprime 2 := hr.coprime_iff_not_dvd.mpr (by
    intro e
    have := Nat.le_of_dvd (by decide : 0 < 2) e
    omega)
  exact (hr.pow_dvd_iff_le_factorization H.1.pos.ne').mp
    ((co.pow_left _).dvd_of_dvd_mul_left g)

lemma sink_count (H : opn n) (hr : r.Prime) (h3 : 3 ≤ r) :
    (sinks n r).card ≤ 1 + (misses n r).card + n.factorization r := by
  unfold sinks
  have c := H.sender_count hr h3
  have e := card_union_le (misses n r) (senders n r)
  have e' := card_insert_le r (misses n r ∪ senders n r)
  omega

lemma common_pool (H : opn n) (hr : r.Prime) (h3 : 3 ≤ r) :
    Covered (follows n r) (sinks n r) (fun _ => r-1) := by
  intro q hq
  obtain ⟨h,he⟩ := mem_filter.mp hq
  refine ⟨row_prime h,show 2 ≤ r-1 by omega,?_⟩
  intro p hp
  have pp := row_prime hp
  have pq := row_dvd hp
  rcases prime_length hr (row_prime h).two_le pp pq with e|e
  · rw [e]
    exact mem_insert_self _ _
  have pd : p ∣ geom q (n.factorization q) :=
    pq.trans (geom_sub_length (row_prime h).two_le (by rwa [Nat.sub_add_cancel hr.pos]))
  have d := pd.trans (row_geom_dvd h)
  rw [H.2] at d
  have pn : p ∣ n := by
    rcases pp.dvd_mul.mp d with h2|hn
    · have ht := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h2
      rw [ht] at e
      exact (hr.not_dvd_one e).elim
    · exact hn
  have pm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pn,H.1.pos.ne'⟩
  refine mem_insert_of_mem ?_
  by_cases a : r ∣ n.factorization p + 1
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨pm,a⟩,e⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨pm,a⟩)

end opn

def thick (n : ℕ) := n.primeFactors.filter fun p => 2 ≤ n.factorization p

lemma thick_covered (n : ℕ) :
    Covered (thick n) (ArithmeticFunction.sigma 1 n).primeFactors (n.factorization) := by
  intro p hp
  obtain ⟨h,ha⟩ := mem_filter.mp hp
  exact ⟨row_prime h,ha,Nat.primeFactors_mono (row_geom_dvd h)
    (ArithmeticFunction.sigma_pos 1 n (Nat.mem_primeFactors.mp h).2.2).ne'⟩

lemma remaining_covered {n q : ℕ} (hq : q ∈ n.primeFactors) {X : Finset ℕ}
    (hs : X ⊆ n.primeFactors.erase q) (ha : ∀ x ∈ X, 2 ≤ n.factorization x) :
    Covered X (ArithmeticFunction.sigma 1 (rest n q)).primeFactors n.factorization := by
  intro x hx
  have dv : geom x (n.factorization x) ∣ ArithmeticFunction.sigma 1 (rest n q) := by
    rw [← rest_sums hq]
    exact dvd_prod_of_mem _ (hs hx)
  exact ⟨row_prime (mem_erase.mp (hs hx)).2,ha _ hx,
    Nat.primeFactors_mono dv (ArithmeticFunction.sigma_pos 1 _ (rest_pos hq).ne').ne'⟩

end OPN
