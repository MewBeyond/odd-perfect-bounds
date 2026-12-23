import Odd.Base

/-! Labelled rows and their realization by odd multiperfect numbers. -/

open Finset
open scoped ArithmeticFunction
namespace OPN

lemma odd_product {ι : Type*} {f : ι → ℕ} (s : Finset ι) (h : ∀ i ∈ s, Odd (f i)) :
    Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

structure Table (ι : Type*) [Fintype ι] where
  q : ι → ℕ
  a : ι → ℕ
  h : ℕ
  q3 : ∀ i, 3 ≤ q i
  odd : ∀ i, Odd (q i)
  a1 : ∀ i, 1 ≤ a i
  h2 : 2 ≤ h
  balance : (∏ i, geom (q i) (a i)) = h * ∏ i, q i ^ a i

namespace Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def value := ∏ i, R.q i ^ R.a i
def size (_ : Table ι) := Fintype.card ι
def s (i : ι) := geom (R.q i) (R.a i)
def y (i : ι) := R.q i ^ (R.a i + 1)
def close (i : ι) := if R.a i = 1 then R.q i else R.y i

lemma pos (i : ι) : 0 < R.q i := by have := R.q3 i; omega
lemma a_pos (i : ι) : 0 < R.a i := R.a1 i
lemma subpos (i : ι) : 0 < R.q i - 1 := by have := R.q3 i; omega
lemma s_pos (i : ι) : 0 < R.s i := geom_pos _ _
lemma y_pos (i : ι) : 0 < R.y i := pow_pos (R.pos i) _
lemma h_pos : 0 < R.h := by have := R.h2; omega
lemma value_pos : 0 < R.value := prod_pos fun i _ => pow_pos (R.pos i) _
lemma value_odd : Odd R.value := by
  exact odd_product _ fun i _ => (R.odd i).pow
lemma size_pos : 0 < R.size := by
  by_contra! h
  have he := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have := R.balance
  simp only [prod_of_isEmpty, mul_one] at this
  exact (by have := R.h2; omega)
lemma s_mul (i : ι) : R.s i * (R.q i - 1) + 1 = R.y i :=
  geom_mul _ _ (R.pos i)
lemma s_lt (i : ι) : R.s i < R.y i :=
  geom_lt_pow (by have := R.q3 i; omega) _
lemma s_gt (i : ι) : R.q i ^ R.a i < R.s i := pow_lt_geom (R.a_pos i)
lemma q_le_close (i : ι) : R.q i ≤ R.close i := by
  unfold close
  split
  · exact le_rfl
  · exact (Nat.le_self_pow (R.a_pos i).ne' _).trans
      ((R.s_gt i).trans (R.s_lt i)).le

lemma s_dvd (i : ι) : R.s i ∣ R.h * R.value := by
  unfold value
  rw [← R.balance]
  exact dvd_prod_of_mem _ (mem_univ i)

lemma h_le : R.h ≤ 2 ^ R.size := by
  apply le_of_mul_le_mul_right _ R.value_pos
  have g := prod_le_prod' (s := (univ : Finset ι)) (f := R.s)
    (g := fun i => 2 * R.q i ^ R.a i) (fun i _ =>
      (geom_lt_twice (show 2 ≤ R.q i from (by have := R.q3 i; omega)) (R.a i)).le)
  simpa only [s, R.balance, prod_mul_distrib, prod_const, card_univ, value, size] using g

def ofNumber {n h : ℕ} (hn : Odd n) (hh : 2 ≤ h) (eq : σ 1 n = h * n) :
    Table ↥n.primeFactors where
  q i := i
  a i := n.factorization i
  h := h
  q3 i := by
    have := (row_prime i.property).two_le
    have := Nat.odd_iff.mp (hn.of_dvd_nat (row_dvd i.property))
    omega
  odd i := hn.of_dvd_nat (row_dvd i.property)
  a1 i := row_pos i.property
  h2 := hh
  balance := by
    have hn0 := hn.pos.ne'
    rw [← prod_subtype n.primeFactors (fun _ => Iff.rfl)
      (fun p => geom p (n.factorization p)),
      ← prod_subtype n.primeFactors (fun _ => Iff.rfl) (fun p => p ^ n.factorization p),
      row_factor hn0, ← sigma_factor hn0, eq]

lemma ofNumber_value {n h : ℕ} (hn : Odd n) (hh : 2 ≤ h) (eq : σ 1 n = h * n) :
    (ofNumber hn hh eq).value = n := by
  change (∏ p : ↥n.primeFactors, (p:ℕ) ^ n.factorization p) = n
  rw [← prod_subtype n.primeFactors (fun _ => Iff.rfl) (fun p => p ^ n.factorization p),
    row_factor hn.pos.ne']

end Table
end OPN
