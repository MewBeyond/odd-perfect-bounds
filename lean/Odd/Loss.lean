import Odd.Cut
import Odd.Log

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def loss (t : ℕ) (i : ι) : ℝ :=
  if R.close i < t then 0 else
    if R.q i < t then 1 / R.close i else 1 / R.q i

def tail (t : ℕ) := ∑ i, R.loss t i

lemma loss_mem (t : ℕ) (i : ι) : R.loss t i ∈ Set.Icc (0 : ℝ) 1 := by
  have h (m : ℕ) (hm : 0 < m) : (1:ℝ)/m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < m)).mpr
      (by exact_mod_cast show 1 ≤ m from hm)⟩
  unfold loss
  split
  · exact ⟨le_rfl, zero_le_one⟩
  split
  · exact h _ ((R.pos i).trans_le (R.q_le_close i))
  · exact h _ (R.pos i)

lemma tail_cap (t : ℕ) : (t : ℝ) * R.tail t ≤ R.size := by
  have term (i : ι) : (t : ℝ) * R.loss t i ≤ 1 := by
    have h (m : ℕ) (hm : 0 < m) (ht : t ≤ m) : (t:ℝ) * (1 / m) ≤ 1 := by
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast ht)
    unfold loss
    split_ifs with hc hq
    · simp
    · exact h _ ((R.pos i).trans_le (R.q_le_close i)) (le_of_not_gt hc)
    · exact h _ (R.pos i) (le_of_not_gt hq)
  unfold tail
  rw [mul_sum]
  simpa [size] using sum_le_sum (s := univ) (fun i _ => term i)

lemma loss_ineq (t : ℕ) (i : ι) :
    (↑(R.top t i * R.q i ^ R.a i) : ℝ) * (1 - R.loss t i) ≤ ↑(R.s i * R.bot t i) ∧
    (↑(R.s i * R.bot t i) : ℝ) * (1 - R.loss t i) ≤ ↑(R.top t i * R.q i ^ R.a i) := by
  unfold loss top bot
  by_cases hc : R.close i < t
  · simp only [hc, if_true, sub_zero, mul_one, le_refl, and_self]
  simp only [if_neg hc]
  have hq₀ : (0:ℝ) < R.q i := by exact_mod_cast R.pos i
  have hs : (R.s i:ℝ) * ((R.q i:ℝ) - 1) + 1 = R.y i := by
    have g := congrArg Nat.cast (R.s_mul i) (α := ℕ) (β := ℝ)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (R.pos i)] using g
  have hy : (R.y i:ℝ) = R.q i * (R.q i:ℝ) ^ R.a i := by simp [y,pow_succ']
  by_cases hq : R.q i < t
  · have he : R.close i = R.y i := if_neg (by
      intro h; exact hc (by simpa [close,h] using hq))
    have hy₀ : (0:ℝ) < R.y i := by exact_mod_cast R.y_pos i
    simp only [hq, if_true, he, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (R.pos i),
      Nat.cast_one, ← hy]
    rw [show (R.s i:ℝ) * (R.q i - (1:ℝ)) = R.y i - 1 by linarith only [hs]]
    have h₁ : (1:ℝ) ≤ R.y i := by exact_mod_cast show 1 ≤ R.y i from R.y_pos i
    constructor <;> field_simp <;> linarith only [h₁]
  · simp only [if_neg hq, one_mul, mul_one, Nat.cast_pow]
    have hg : (R.q i : ℝ) ^ R.a i < R.s i := by exact_mod_cast R.s_gt i
    constructor
    · exact le_trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))) hg.le
    · field_simp
      linarith only [hs,hy]

end OPN.Table
