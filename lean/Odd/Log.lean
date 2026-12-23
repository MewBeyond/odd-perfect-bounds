import Odd.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Logarithmic bookkeeping for positive integer products. -/

open Finset Real
noncomputable section
namespace OPN

def L (n : ℕ) : ℝ := Real.log n

lemma L_one : L 1 = 0 := by simp [L]

lemma L_nn {n : ℕ} (h : 0 < n) : 0 ≤ L n :=
  log_nonneg (by exact_mod_cast show 1 ≤ n from h)

lemma L_lt_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : L n < L m ↔ n < m := by
  unfold L
  rw [log_lt_log_iff (by positivity) (by positivity)]
  norm_cast

lemma L_le {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : L n ≤ L m :=
  log_le_log (by positivity) (by exact_mod_cast h)

lemma L_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : L (n*m) = L n + L m := by
  simp only [L, Nat.cast_mul]
  exact log_mul (by positivity) (by positivity)

lemma L_pow (n a : ℕ) : L (n^a) = a * L n := by simp [L, log_pow]

lemma L_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ i ∈ s, 0 < f i) :
    L (∏ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  simp only [L, Nat.cast_prod]
  exact log_prod s _ (fun i hi => by have := h i hi; positivity)

lemma L_exp {n : ℕ} (h : 0 < n) : exp (L n) = n :=
  exp_log (by positivity)

lemma L_le_self {n : ℕ} (h : 0 < n) : L n ≤ n := by
  exact (log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)

lemma L_two : L 2 ≤ 1 := by
  unfold L
  norm_num
  linarith [Real.log_two_lt_d9]

lemma L_le_of_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n ∣ m) :
    L n ≤ L m := L_le hn (Nat.le_of_dvd hm h)

end OPN
