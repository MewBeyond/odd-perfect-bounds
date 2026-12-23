import Odd.Binomial

open Finset
noncomputable section
namespace OPN

lemma sphere_rate {h d n : ℕ} {b c : ℝ} (hb : 0 < b)
    (low : b^h ≤ c * ((h:ℝ)+1) * h.choose (h/d))
    (hi : n * h.choose (h/d) ≤ 51 * 2^h) :
    (n:ℝ) ≤ 51 * c * (h+1:ℝ) * (2/b)^h := by
  have hc : 0 ≤ c := by
    by_contra! e
    have t : c * ((h:ℝ)+1) * (h.choose (h/d):ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg e.le (by positivity))
        (by positivity)
    exact (pow_pos hb h).not_ge (low.trans t)
  have high : (n:ℝ) * h.choose (h/d) ≤ 51 * (2:ℝ)^h := by exact_mod_cast hi
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hb _)]
  linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg n (α := ℝ)),
    mul_le_mul_of_nonneg_left high (show 0 ≤ c * (h+1:ℝ) by positivity)]

lemma easy_rate {h n : ℕ} (s : n * h.choose (h/45) ≤ 51 * 2^h) :
    (n:ℝ) ≤ 10^6 * (1.899:ℝ)^h := by
  have e := sphere_rate (by norm_num) (bin45 h) s
  have z : (h:ℝ)+1 ≤ 100 * (1.01:ℝ)^h := by
    linarith only [one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 1.01 by norm_num) h]
  refine e.trans ?_
  have v := pow_le_pow_left₀ (show (0:ℝ) ≤ 1.01*(2/1.11) by norm_num)
    (show (1.01:ℝ)*(2/1.11) ≤ 1.899 by norm_num) h
  rw [mul_pow] at v
  linarith only [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ (2/1.11:ℝ)^h by positivity),
    v,show (0:ℝ) ≤ (1.899:ℝ)^h by positivity]

lemma hard_rate {h n : ℕ} (s : n * h.choose (h/25) ≤ 51 * 2^h) :
    90 * (h:ℝ) * (80/79:ℝ)^(9*h) * n ≤ 10^12 * (1.899:ℝ)^h := by
  have e := sphere_rate (by norm_num) (bin25 h) s
  have z : (h:ℝ)+1 ≤ 1000 * (1.001:ℝ)^h := by
    linarith only [one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 1.001 by norm_num) h]
  have y : (h:ℝ)*(h+1) ≤ (1000 * (1.001:ℝ)^h)^2 :=
    (mul_le_mul (by linarith only [z] : (h:ℝ) ≤ _) z (by positivity) (by positivity)).trans_eq
      (sq _).symm
  have v := pow_le_pow_left₀ (show (0:ℝ) ≤ 1.001^2 * ((80/79)^9 * (2/1.1828)) by norm_num)
    (show (1.001:ℝ)^2 * ((80/79)^9 * (2/1.1828)) ≤ 1.899 by norm_num) h
  rw [mul_pow,← pow_mul,mul_comm 2 h,pow_mul,mul_pow,← pow_mul (80/79:ℝ)] at v
  linarith only [
    mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ h * (80/79:ℝ)^(9*h) by positivity),
    mul_le_mul_of_nonneg_right y (show (0:ℝ) ≤ (80/79:ℝ)^(9*h) * (2/1.1828:ℝ)^h by positivity),
    v, show (0:ℝ) ≤ (1.899:ℝ)^h by positivity]

end OPN
