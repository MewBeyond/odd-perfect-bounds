import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite geometric sums and the prime rows of an integer. -/

open Finset
open scoped ArithmeticFunction

namespace OPN

def geom (x a : ℕ) : ℕ := ∑ i ∈ range (a + 1), x ^ i

def omegaN (n : ℕ) := n.primeFactors.card

lemma geom_mul (x a : ℕ) (hx : 0 < x) :
    geom x a * (x - 1) + 1 = x ^ (a + 1) := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ x from hx), geom] using geom_sum_mul_add (x - 1) (a + 1)

lemma geom_pos (x a : ℕ) : 0 < geom x a := by
  unfold geom
  rw [sum_range_succ']
  simp

lemma pow_lt_geom {x a : ℕ} (ha : 0 < a) : x ^ a < geom x a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  change x ^ (b + 1) < ∑ j ∈ range (b + 1 + 1), x ^ j
  rw [sum_range_succ]
  exact Nat.lt_add_of_pos_left (geom_pos x b)

lemma geom_lt_pow {x : ℕ} (hx : 2 ≤ x) (a : ℕ) : geom x a < x ^ (a+1) := by
  have := geom_mul x a (by omega)
  have := Nat.le_mul_of_pos_right (geom x a) (show 0 < x - 1 by omega)
  omega

lemma geom_lt_twice {x : ℕ} (hx : 2 ≤ x) (a : ℕ) : geom x a < 2 * x ^ a := by
  have g := geom_mul x a (by omega)
  rw [pow_succ] at g
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (x-1))
  have q : x ≤ 2 * (x-1) := by omega
  nlinarith [Nat.mul_le_mul_left (x ^ a) q]

lemma geom_congr (x a : ℕ) : ∃ z, geom x a = x * z + 1 := by
  refine ⟨∑ j ∈ range a, x ^ j, ?_⟩
  simp only [geom, sum_range_succ', pow_succ', pow_zero, mul_sum]

lemma geom_coprime (x a : ℕ) : (geom x a).Coprime x := by
  obtain ⟨z,h⟩ := geom_congr x a
  rw [h, Nat.coprime_mul_left_add_left]
  exact Nat.coprime_one_left _

lemma sigma_factor {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa only [geom, mul_one] using
    (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn)

lemma row_factor {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.factorization_prod_pow_eq_self hn

lemma row_pos {p n : ℕ} (h : p ∈ n.primeFactors) : 0 < n.factorization p := by
  obtain ⟨hp,hpn,hn⟩ := Nat.mem_primeFactors.mp h
  exact hp.factorization_pos_of_dvd hn hpn

lemma row_prime {p n : ℕ} (h : p ∈ n.primeFactors) : p.Prime :=
  (Nat.mem_primeFactors.mp h).1

lemma row_dvd {p n : ℕ} (h : p ∈ n.primeFactors) : p ∣ n :=
  (Nat.mem_primeFactors.mp h).2.1

lemma row_geom_dvd {p n : ℕ} (h : p ∈ n.primeFactors) :
    geom p (n.factorization p) ∣ σ 1 n := by
  rw [sigma_factor (Nat.mem_primeFactors.mp h).2.2]
  exact dvd_prod_of_mem _ h

end OPN
