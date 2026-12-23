import Odd.Parity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient

open Finset
noncomputable section
namespace OPN

lemma prime_length {r q p : ℕ} (hr : r.Prime) (hq : 2 ≤ q) (hp : p.Prime)
    (hd : p ∣ geom q (r-1)) : p = r ∨ r ∣ p-1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hc := geom_mul q (r-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ r from hr.pos)] at hc
  have hm : (q : ZMod p)^r = 1 := by
    have e := congrArg (fun n : ℕ => (n:ZMod p)) hc
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,zero_add] at e
    exact e.symm
  have h0 : (q:ZMod p) ≠ 0 := by
    intro t
    rw [t,zero_pow hr.ne_zero] at hm
    exact zero_ne_one hm
  let u := Units.mk0 (q:ZMod p) h0
  have ht : u ^ r = 1 := Units.ext (by simpa [u] using hm)
  rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one ht) with e|e
  · have g : (q:ZMod p) = 1 := congrArg Units.val (orderOf_eq_one_iff.mp e)
    have hx := (ZMod.natCast_eq_natCast_iff q 1 p).mp (by simpa using g)
    have v := (geom_modeq hx (r-1)).dvd_iff (dvd_refl p)
    rw [Nat.sub_add_cancel (show 1 ≤ r from hr.pos)] at v
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hr).mp (v.mp hd))
  · have g := orderOf_dvd_card (x := u)
    rw [e,ZMod.card_units_eq_totient,Nat.totient_prime hp] at g
    exact Or.inr g

def misses (n r : ℕ) := n.primeFactors.filter fun q => ¬ r ∣ n.factorization q + 1
def follows (n r : ℕ) := n.primeFactors.filter fun q => r ∣ n.factorization q + 1
def senders (n r : ℕ) := (follows n r).filter fun q => r ∣ q-1

lemma split_count (n r : ℕ) : (follows n r).card + (misses n r).card = omegaN n :=
  filter_card_add_filter_neg_card_eq_card _

lemma sender_divides {n q r : ℕ} (h : q ∈ senders n r) : r ∣ geom q (n.factorization q) := by
  obtain ⟨g,hq⟩ := mem_filter.mp h
  obtain ⟨u,hr⟩ := mem_filter.mp g
  have e : 1 ≡ q [MOD r] := (Nat.modEq_iff_dvd' (row_prime u).pos).mpr hq
  exact ((geom_modeq e.symm _).dvd_iff (dvd_refl r)).mpr hr

lemma sender_payment {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    r^(senders n r).card ∣ ArithmeticFunction.sigma 1 n := by
  have sb : senders n r ⊆ n.primeFactors := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  rw [← prod_const, sigma_factor hn]
  exact (prod_dvd_prod_of_dvd _ (fun q => geom q (n.factorization q))
    (fun _ h => sender_divides h)).trans (prod_dvd_prod_of_subset _ _ _ sb)

end OPN
