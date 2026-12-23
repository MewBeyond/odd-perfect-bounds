import Odd.Component

open Finset
noncomputable section
namespace OPN

lemma geom_sub_length {x a b : ℕ} (hx : 2 ≤ x) (hd : b+1 ∣ a+1) :
    geom x b ∣ geom x a := by
  have h := Nat.pow_sub_one_dvd_pow_sub_one x hd
  have h0 : 0 < x := by omega
  rw [← geom_mul x b h0,← geom_mul x a h0, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
  exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < x-1)).mp h

lemma geom_modeq {x m : ℕ} (hx : x ≡ 1 [MOD m]) (a : ℕ) : geom x a ≡ a+1 [MOD m] := by
  induction a with
  | zero => simp [geom, Nat.ModEq]
  | succ a ih =>
    have hp : x^(a+1) ≡ 1 [MOD m] := by simpa using hx.pow (a+1)
    have he : geom x (a.succ) = geom x a + x^(a+1) := by
      unfold geom
      rw [sum_range_succ]
    rw [he]
    exact ih.add hp

lemma geom_parity {q : ℕ} (h : Odd q) (a : ℕ) : 2 ∣ geom q a ↔ Odd a := by
  have hx : q ≡ 1 [MOD 2] := Nat.odd_iff.mp h
  have g := geom_modeq hx a
  change geom q a % 2 = (a+1) % 2 at g
  rw [Nat.odd_iff]
  omega

lemma geom_one (x : ℕ) : geom x 1 = x + 1 := by
  simp [geom,sum_range_succ,add_comm]

lemma geom_three (x : ℕ) : geom x 3 = (x+1)*(x^2+1) := by
  simp only [geom,sum_range_succ,pow_zero,pow_one,range_zero,sum_empty]
  ring

def special (n q : ℕ) : Prop := q ∈ n.primeFactors ∧ Odd (n.factorization q)

namespace opn

variable {n : ℕ}

lemma row_odd (H : opn n) {q : ℕ} (h : q ∈ n.primeFactors) : Odd q :=
  H.1.of_dvd_nat (row_dvd h)

lemma no_four (H : opn n) : ¬ 4 ∣ ArithmeticFunction.sigma 1 n := by
  rw [H.2]
  have := Nat.odd_iff.mp H.1
  omega

lemma special_exists (H : opn n) : ∃ q, special n q := by
  have d : 2 ∣ ∏ q ∈ n.primeFactors, geom q (n.factorization q) := by
    rw [← sigma_factor H.1.pos.ne',H.2]
    exact dvd_mul_right _ _
  obtain ⟨q,hq,hg⟩ := (Nat.prime_two.prime.dvd_finset_prod_iff _).mp d
  exact ⟨q,hq,(geom_parity (H.row_odd hq) _).mp hg⟩

lemma even_others (H : opn n) {q : ℕ} (hq : special n q) {x : ℕ}
    (hx : x ∈ n.primeFactors.erase q) : Even (n.factorization x) := by
  by_contra h
  have u := (geom_parity (H.row_odd hq.1) _).mpr hq.2
  have d : geom x (n.factorization x) ∣ ArithmeticFunction.sigma 1 (rest n q) := by
    rw [← rest_sums hq.1]
    exact dvd_prod_of_mem _ hx
  have v := ((geom_parity (H.row_odd (mem_erase.mp hx).2) _).mpr (Nat.not_even_iff_odd.mp h)).trans d
  apply H.no_four
  rw [← rest_sigma hq.1]
  exact mul_dvd_mul v u

lemma special_unique (H : opn n) {q p : ℕ} (hq : special n q) (hp : special n p) :
    q = p := by
  by_contra h
  exact Nat.not_even_iff_odd.mpr hp.2 (H.even_others hq (mem_erase.mpr ⟨Ne.symm h,hp.1⟩))

lemma special_mod (H : opn n) {q : ℕ} (hq : special n q) :
    q % 4 = 1 ∧ n.factorization q % 4 = 1 := by
  have h0 := Nat.odd_iff.mp (H.row_odd hq.1)
  have h1 := Nat.odd_iff.mp hq.2
  have h2 := (row_prime hq.1).two_le
  have no : ¬ 4 ∣ geom q (n.factorization q) :=
    fun hd => H.no_four (hd.trans (row_geom_dvd hq.1))
  constructor
  · by_contra h
    apply no
    have g := geom_sub_length h2 (a := n.factorization q) (b := 1) (by omega)
    rw [geom_one] at g
    exact dvd_trans (by omega) g
  · by_contra h
    apply no
    have g := geom_sub_length h2 (a := n.factorization q) (b := 3) (by omega)
    rw [geom_three] at g
    have e := Nat.odd_iff.mp ((H.row_odd hq.1).pow (n := 2))
    exact dvd_trans (mul_dvd_mul (show 2 ∣ q+1 by omega) (show 2 ∣ q^2+1 by omega)) g

lemma many_powers (H : opn n) {q : ℕ} (hq : special n q) {p : ℕ}
    (hp : p ∈ n.primeFactors.erase q) : 2 ≤ n.factorization p := by
  have hpos := row_pos (mem_erase.mp hp).2
  have hpar := Nat.even_iff.mp (H.even_others hq hp)
  omega

lemma square (H : opn n) {q : ℕ} (hq : special n q) :
    ∃ m : ℕ, rest n q = m^2 ∧ ¬ q ∣ m := by
  let m := ∏ p ∈ n.primeFactors.erase q, p ^ (n.factorization p / 2)
  have he : rest n q = m^2 := by
    unfold m
    rw [← rest_product hq.1,← prod_pow]
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    have h := Nat.even_iff.mp (H.even_others hq hp)
    congr 1
    omega
  exact ⟨m,he,fun hd => prime_avoids hq.1 (he.symm ▸ dvd_pow hd (by decide : 2 ≠ 0))⟩

theorem euler (H : opn n) :
    ∃ q : ℕ, special n q ∧ (∀ p, special n p → p = q) ∧
      q % 4 = 1 ∧ n.factorization q % 4 = 1 ∧
      ∃ m : ℕ, ¬ q ∣ m ∧ n = q ^ n.factorization q * m^2 := by
  obtain ⟨q,hq⟩ := H.special_exists
  obtain ⟨m,hm,h0⟩ := H.square hq
  refine ⟨q,hq,fun _ hp => H.special_unique hp hq,(H.special_mod hq).1,(H.special_mod hq).2,
    m,h0,?_⟩
  rw [← hm,mul_comm]
  exact (decompose hq.1).symm

end opn

end OPN
