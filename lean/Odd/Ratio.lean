import Odd.Slope

open Finset
noncomputable section
namespace OPN.Chain

variable {κ : ℝ} {x y i j : ℕ} {X : ℕ → ℕ}

lemma Near.label_three (h : Near κ x y) : 3 ≤ label x y := by
  have lt : y^2 < label x y * y^2 := by
    rw [← h.row,F]
    nlinarith [h.step]
  have e := lt_of_mul_lt_mul_right (show 1 * y^2 < label x y * y^2 by simpa using lt)
    (Nat.zero_le _)
  have k : F x % 2 = 1 := by
    have a : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rw [F,sq,Nat.add_mod _ 1,Nat.add_mod (x*x) x,Nat.mul_mod x x]
    rcases a with a|a <;> rw [a]
  by_contra! b
  rw [h.row,show label x y = 2 by omega,Nat.mul_mod_right] at k
  omega

lemma Near.separated (h : Near κ x y) : 4*(y:ℝ) < 3*(x:ℝ) := by
  have a : 3*y^2 ≤ x^2+x+1 := by
    change _ ≤ F x
    rw [h.row]
    exact Nat.mul_le_mul_right _ h.label_three
  have t : 3 ≤ x := h.base.trans_lt h.step
  have b : 4*y < 3*x := by
    by_contra! g
    nlinarith only [a,pow_le_pow_left₀ (show 0 ≤ 3*x from Nat.zero_le _) g 2,
      Nat.mul_le_mul_right x t, t]
  exact_mod_cast b

lemma Near.surd_step (h : Near κ x y) : 12 ≤ 7*Real.sqrt (label x y) := by
  have s : (3:ℝ) ≤ label x y := by exact_mod_cast h.label_three
  have f := Real.sq_sqrt (show (0:ℝ) ≤ label x y by positivity)
  nlinarith only [f,s,Real.sqrt_nonneg (label x y)]

lemma offset_bound (e : i ≤ j) (g : ∀ t < j, Near κ (X t) (X (t+1))) :
    5 * offset (jumpLabel X) i j ≤ 7 * root X i j := by
  induction j, e using Nat.le_induction with
  | base => simp [offset,root,segment]
  | @succ j e ih =>
    have h := g j (Nat.lt_succ_self _)
    have u := mul_le_mul_of_nonneg_left h.surd_step
      (show 0 ≤ root X i j from Real.sqrt_nonneg _)
    have a : root X i (j+1) = root X i j * Real.sqrt (label (X j) (X (j+1))) := by
      unfold root segment
      rw [prod_Ico_succ_top e,Nat.cast_mul,Real.sqrt_mul (by positivity)]
      rfl
    rw [offset_succ _ e,a]
    change 5 * (offset (jumpLabel X) i j + root X i j) ≤ _
    linarith only [u,ih (fun t ht => g t (Nat.lt.step ht))]

end OPN.Chain
