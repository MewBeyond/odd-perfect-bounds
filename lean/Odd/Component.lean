import Odd.Table
import Odd.Rad

open Finset
noncomputable section
namespace OPN

def opn (n : ℕ) : Prop := Odd n ∧ ArithmeticFunction.sigma 1 n = 2 * n

def powerPart (n q : ℕ) := q ^ n.factorization q
def rest (n q : ℕ) := n / powerPart n q
def componentIndex (n q : ℕ) := ArithmeticFunction.sigma 1 (rest n q) / powerPart n q

variable {n q : ℕ}

lemma power_pos (h : q ∈ n.primeFactors) : 0 < powerPart n q := pow_pos (row_prime h).pos _
lemma power_dvd (h : q ∈ n.primeFactors) : powerPart n q ∣ n :=
  ((row_prime h).pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp h).2.2).mpr le_rfl

lemma decompose (h : q ∈ n.primeFactors) : rest n q * powerPart n q = n :=
  Nat.div_mul_cancel (power_dvd h)

lemma rest_pos (h : q ∈ n.primeFactors) : 0 < rest n q :=
  Nat.pos_of_mul_pos_right ((decompose h).symm ▸ Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp h).2.2 :
    0 < rest n q * powerPart n q)

lemma rest_product (h : q ∈ n.primeFactors) :
    ∏ x ∈ n.primeFactors.erase q, x ^ n.factorization x = rest n q := by
  apply Nat.eq_of_mul_eq_mul_right (power_pos h)
  rw [decompose h, powerPart, prod_erase_mul _ (fun x => x ^ n.factorization x) h,
    row_factor (Nat.mem_primeFactors.mp h).2.2]

lemma prime_avoids (h : q ∈ n.primeFactors) : ¬ q ∣ rest n q := by
  rw [← rest_product h]
  intro he
  obtain ⟨x,hx,hxd⟩ := ((row_prime h).prime.dvd_finset_prod_iff
    (fun x => x ^ n.factorization x)).mp he
  obtain ⟨hne,hm⟩ := mem_erase.mp hx
  exact hne ((Nat.prime_dvd_prime_iff_eq (row_prime h) (row_prime hm)).mp
    ((row_prime h).dvd_of_dvd_pow hxd)).symm

lemma rest_sigma (h : q ∈ n.primeFactors) :
    ArithmeticFunction.sigma 1 (rest n q) * geom q (n.factorization q) =
      ArithmeticFunction.sigma 1 n := by
  have co := (((row_prime h).coprime_iff_not_dvd.mpr (prime_avoids h)).pow_left
    (n.factorization q)).symm
  have eq := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime co
  change ArithmeticFunction.sigma 1 (rest n q * powerPart n q) = _ at eq
  rw [decompose h,ArithmeticFunction.sigma_one_apply_prime_pow (row_prime h)] at eq
  exact eq.symm

lemma rest_sums (h : q ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors.erase q, geom p (n.factorization p) =
      ArithmeticFunction.sigma 1 (rest n q) := by
  apply Nat.eq_of_mul_eq_mul_right (geom_pos q (n.factorization q))
  rw [rest_sigma h,prod_erase_mul _ (fun x => geom x (n.factorization x)) h,
    ← sigma_factor (Nat.mem_primeFactors.mp h).2.2]

namespace opn

lemma index_divides (H : opn n) (h : q ∈ n.primeFactors) :
    powerPart n q ∣ ArithmeticFunction.sigma 1 (rest n q) := by
  apply ((geom_coprime q (n.factorization q)).symm.pow_left _).dvd_of_dvd_mul_right
  rw [rest_sigma h,H.2]
  exact dvd_mul_of_dvd_right (power_dvd h) _

lemma pay (H : opn n) (h : q ∈ n.primeFactors) :
    powerPart n q * componentIndex n q = ArithmeticFunction.sigma 1 (rest n q) :=
  Nat.mul_div_cancel' (H.index_divides h)

lemma returns (H : opn n) (h : q ∈ n.primeFactors) :
    componentIndex n q * geom q (n.factorization q) = 2 * rest n q := by
  apply Nat.eq_of_mul_eq_mul_left (power_pos h)
  rw [← mul_assoc,H.pay h,rest_sigma h,H.2,mul_left_comm,mul_comm (powerPart n q),decompose h]

lemma index_pos (H : opn n) (h : q ∈ n.primeFactors) : 0 < componentIndex n q := by
  have g := ArithmeticFunction.sigma_pos 1 _ (rest_pos h).ne'
  rw [← H.pay h] at g
  exact Nat.pos_of_mul_pos_left g

lemma index_avoids (H : opn n) (h : q ∈ n.primeFactors) : ¬ q ∣ componentIndex n q := by
  intro hd
  have de := dvd_mul_of_dvd_left hd (geom q (n.factorization q))
  rw [H.returns h] at de
  rcases (row_prime h).dvd_mul.mp de with h2|he
  · have odd := Nat.odd_iff.mp (H.1.of_dvd_nat (row_dvd h))
    have := (row_prime h).two_le
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · exact prime_avoids h he

lemma index_support (H : opn n) (h : q ∈ n.primeFactors) :
    (ArithmeticFunction.sigma 1 (rest n q)).primeFactors =
      insert q (componentIndex n q).primeFactors := by
  rw [← H.pay h, Nat.primeFactors_mul (power_pos h).ne' (H.index_pos h).ne', powerPart,
    Nat.primeFactors_pow _ (row_pos h).ne', (row_prime h).primeFactors,singleton_union]

lemma index_count (H : opn n) (h : q ∈ n.primeFactors) :
    omegaN (ArithmeticFunction.sigma 1 (rest n q)) = 1 + omegaN (componentIndex n q) := by
  have hm : q ∉ (componentIndex n q).primeFactors := fun he => H.index_avoids h (row_dvd he)
  rw [omegaN, H.index_support h, card_insert_of_notMem hm, omegaN, add_comm]

end opn

end OPN
