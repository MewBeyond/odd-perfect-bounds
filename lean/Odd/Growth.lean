import Odd.Savings

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

lemma capital_budget :
    R.capital * 3 ≤ eps * (10^24 * (1+budget)) * (1 + 0.00001 * R.size) := by
  unfold capital eps
  have hn := Nat.cast_nonneg (α := ℝ) R.size
  linarith only [hn, budget_nn, mul_nonneg budget_nn hn, R.h_log]

theorem growth (P : R.Genuine) (B : BInput) :
    L R.value ≤ 10^24 * (1 + budget) * growthBase ^ R.size := by
  have h1 : 0 < eps := by norm_num [eps]
  have h2 : 0 < 1 + 0.00001 * (R.size:ℝ) := by positivity
  have h3 : 0 < growthBase := by norm_num [growthBase]
  apply (mul_le_mul_iff_right₀ h1).mp
  apply (mul_le_mul_iff_left₀ h2).mp
  refine (mul_le_mul_of_nonneg_right P.end_lower h2.le).trans ((P.end_upper B).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right R.capital_budget (pow_pos h3 R.size).le]

theorem growth_number (B : BInput) {n h : ℕ} (hn : Odd n) (hh : 2 ≤ h)
    (eq : ArithmeticFunction.sigma 1 n = h*n) :
    L n ≤ 10^24 * (1 + budget) * growthBase ^ omegaN n := by
  have g : (ofNumber hn hh eq).Genuine :=
    ⟨fun i => row_prime i.property,fun _ _ hi => Subtype.ext hi⟩
  have t := (ofNumber hn hh eq).growth g B
  rw [ofNumber_value, size, Fintype.card_coe] at t
  exact t

end OPN.Table
