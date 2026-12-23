import Odd.Sharing

open Finset
noncomputable section
namespace OPN.Meet

def base (D : ℝ) := Real.exp (1/(2*(D+1)))

lemma base_gt {D : ℝ} (h : 0 ≤ D) : 1 < base D :=
  Real.one_lt_exp_iff.mpr (by positivity)

lemma power_cap {D x : ℝ} (h : 0 ≤ D) (hx : 0 ≤ x) {s : ℕ} (hs : (s:ℝ) ≤ D*x) :
    (base D)^s ≤ Real.exp (x/2) := by
  rw [base,← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)]
  linarith only [hs,hx]

lemma half_bound {C x : ℝ} (hx : 0 < x) (hc : (4*C)^2 ≤ x) :
    4*C*Real.exp (Real.log x / 2) ≤ x := by
  have t := Real.exp_pos (Real.log x / 2)
  have e : Real.exp (Real.log x / 2) ^ 2 = x := by
    rw [sq,← Real.exp_add,add_halves,Real.exp_log hx]
  have b : 4*C ≤ Real.exp (Real.log x / 2) := by nlinarith only [t,hc,e]
  exact (mul_le_mul_of_nonneg_right b t.le).trans_eq (by rw [← sq,e])

lemma many_large {k : ℕ} {C : ℝ} (hc : 0 < C) (hk : 0 < k) (hn : (4*C)^2 ≤ k)
    (E : Finset ℕ) (hp : ∀ x ∈ E, 0 < x)
    (g : (k:ℝ) ≤ C * (Real.exp (L k / 2) + E.card)) :
    (k:ℝ)*L k ≤ 8*C*weightOf E := by
  let X := E.filter fun x => L x ≤ L k / 2
  have h : X ⊆ E := filter_subset ..
  have s := count_small X (L k / 2) (fun _ hx => hp _ (h hx)) (fun _ hx => (mem_filter.mp hx).2)
  have l : ((E \ X).card:ℝ) * (L k / 2) ≤ weightOf E := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans (weight_le (show E \ X ⊆ E from sdiff_subset))
    intro i hi
    exact le_of_not_ge fun z => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,z⟩)
  have e : ((E \ X).card:ℝ) + X.card = E.card := by exact_mod_cast card_sdiff_add_card_eq_card h
  have a : 4*C*Real.exp (L k / 2) ≤ k := half_bound (by exact_mod_cast hk) hn
  have y : (k:ℝ) ≤ 4*C*(E \ X).card := by
    linarith only [g,mul_le_mul_of_nonneg_left s hc.le,a,congrArg (C*·) e]
  linarith only [mul_le_mul_of_nonneg_left l hc.le,mul_le_mul_of_nonneg_right y (L_nonneg k)]

theorem log_many (V : VInput) {D : ℝ} (hd : 0 ≤ D) :
    ∃ c K : ℝ, 0 < c ∧ ∀ {n : ℕ}, opn n → K ≤ omegaN n →
      ∀ S : Finset ℕ, (S.card:ℝ) ≤ D * L (omegaN n) →
        c * omegaN n * L (omegaN n) ≤ multiplicityCost n S := by
  obtain ⟨δ,u,g⟩ := repeated_budget (θ := 1/2) V (by norm_num) (by norm_num)
  obtain ⟨C,h,a⟩ := g (base_gt hd)
  have hc := zero_lt_one.trans_le h
  refine ⟨δ / (16*C),(4*C)^2,by positivity,fun {n} H k S hs => ?_⟩
  have m := many_large hc H.kpos k (paid δ n S)
    (fun _ hx => (row_prime (paid_subset _ _ _ hx)).pos)
    ((a H S).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (power_cap hd (L_nonneg _) hs) _) hc.le))
  have r : weightOf (paid δ n S) ≤ ∑ x ∈ paid δ n S, massAt n x :=
    sum_le_sum fun _ hx => mass_unit (paid_subset _ _ _ hx)
  have j := (mul_le_mul_of_nonneg_left r u.le).trans (paid_mass n S)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left m u.le,mul_le_mul_of_nonneg_left j hc.le]

end OPN.Meet
