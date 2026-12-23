import Odd.Log

open Finset
noncomputable section
namespace OPN

def primorial (S : Finset ℕ) := ∏ p ∈ S, p

def rad (n : ℕ) := primorial n.primeFactors

lemma primorial_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) : 0 < primorial S :=
  prod_pos fun p hp => (hS p hp).pos

lemma rad_pos (n : ℕ) : 0 < rad n := primorial_pos fun _ hp => row_prime hp

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma mem_rad {p n : ℕ} (h : p ∈ n.primeFactors) : p ∣ rad n :=
  dvd_prod_of_mem (fun x => x) h

lemma rad_cover {n m : ℕ} (hm : 0 < m)
    (cover : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : rad n ∣ m := by
  refine dvd_trans (prod_dvd_prod_of_subset n.primeFactors m.primeFactors (fun x => x) ?_) (rad_dvd _)
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨row_prime hp,cover p (row_prime hp) (row_dvd hp),hm.ne'⟩

lemma rad_factors (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod fun _ hp => row_prime hp

lemma L_rad (n : ℕ) : L (rad n) = ∑ p ∈ n.primeFactors, L p :=
  L_prod _ fun _ h => (row_prime h).pos

lemma dvd_rad_of_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (d : p ∣ n) : p ∣ rad n :=
  mem_rad (Nat.mem_primeFactors.mpr ⟨hp,d,hn.ne'⟩)

lemma prime_eq_of_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 0 < a)
    (he : p ^ a = q ^ b) : p = q := by
  have dvd : p ∣ q ^ b := he ▸ dvd_pow_self p ha.ne'
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dvd)

end OPN
