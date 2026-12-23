import Odd.Owners

open Finset
noncomputable section
namespace OPN.Meet

variable {n q x y : ℕ} {S : Finset ℕ}

lemma log_lower (H : opn n) (hx : x ∈ n.primeFactors) : 1 ≤ L x := by
  have h3 : 3 ≤ x := by
    have := (row_prime hx).two_le
    have := Nat.odd_iff.mp (H.row_odd hx)
    omega
  apply le_trans _ (L_le (by decide : 0 < 3) h3)
  unfold L
  norm_num
  rw [← Real.exp_le_exp,Real.exp_log (by norm_num : (0:ℝ) < 3)]
  linarith [Real.exp_one_lt_d9]

lemma base_mass (H : opn n) (hx : x ∈ n.primeFactors) : 1 ≤ massAt n x :=
  (log_lower H hx).trans (mass_unit hx)

lemma child_power (H : opn n) (hq : special n q) (hx : x ∈ n.primeFactors)
    (ha : n.factorization x = 2) (hy : y ∈ direct n q S x) :
    y^2 ∣ powerPart n y ∧ powerPart n y ∣ Chain.F x ∧ powerPart n y ≤ x^2 := by
  have e := direct_divides H hx hy
  rw [row,ha,← Chain.F_geom] at e
  refine ⟨pow_dvd_pow _ (H.many_powers hq (direct_mem hy).1),e,?_⟩
  have u := lt_of_le_of_lt (Nat.le_of_dvd (Chain.F_pos _) e)
    (Chain.F_gap x (row_prime hx).pos)
  obtain ⟨b,g⟩ := H.even_others hq (direct_mem hy).1
  rw [powerPart,g,← two_mul,mul_comm, pow_mul] at u ⊢
  have a : y^b ≤ x := by
    by_contra! h
    exact u.not_ge (Nat.pow_le_pow_left h 2)
  exact Nat.pow_le_pow_left a 2

lemma descent (H : opn n) (hq : special n q) (hx : x ∈ n.primeFactors)
    (ha : n.factorization x = 2) (hy : y ∈ direct n q S x) :
    y < x ∧ y^2 ∣ Chain.F x ∧ massAt n y ≤ massAt n x := by
  obtain ⟨u,e,a⟩ := child_power H hq hx ha hy
  refine ⟨?_,u.trans e,?_⟩
  · have b := (Nat.le_of_dvd (power_pos (direct_row hy)) u).trans a
    have c : y ≤ x := by nlinarith
    apply lt_of_le_of_ne c
    intro he
    subst y
    have d := row_dvd (direct_mem hy).2.2
    have t := geom_coprime x (n.factorization x)
    exact (row_prime hx).not_dvd_one (show x ∣ 1 from t.gcd_eq_one ▸ (Nat.dvd_gcd d (dvd_refl x) : x ∣ (geom x (n.factorization x)).gcd x))
  have g := L_le (power_pos (direct_row hy)) a
  rw [powerPart,L_pow,L_pow] at g
  rw [massAt,massAt,ha]
  exact g

end OPN.Meet
