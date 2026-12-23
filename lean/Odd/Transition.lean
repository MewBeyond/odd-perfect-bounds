import Odd.Calibration
import Odd.Discount

open Finset
noncomputable section
namespace OPN.Rate

variable {θ : ℝ} (D : Rate θ)

lemma edge_cost (w : ℕ → ℝ) (X : Finset ℕ) {x y : ℕ}
    (hx : x ∈ X) (hy : 0 < w y) (hs : w y ≤ w x)
    (near : (1-D.κ) * w x ≤ w y → y ∈ X → Chain.Near D.κ x y) :
    D.factor X x * w y ≤ D.ρ^2 * (w x)^(1-θ) * (D.factor X y * (w y)^θ) := by
  have p := hy.trans_le hs
  have e : D.factor X x * (w y)^(1-θ) ≤ D.ρ^2 * D.factor X y * (w x)^(1-θ) := by
    rcases le_total ((1-D.κ) * w x) (w y) with h|h
    · exact mul_le_mul (D.near_price hx (near h))
        (Real.rpow_le_rpow hy.le hs (sub_nonneg.mpr D.hi.le))
        (Real.rpow_nonneg hy.le _) (mul_nonneg (sq_nonneg _) (D.min_pos.le.trans (D.bounds X y).1))
    have g := Real.rpow_le_rpow hy.le h (sub_nonneg.mpr D.hi.le)
    rw [Real.mul_rpow (by linarith only [D.small] : 0 ≤ 1-D.κ) p.le] at g
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hy.le _) (D.bounds X x).2).trans
      (g.trans (mul_le_mul_of_nonneg_right (D.far_price X y) (Real.rpow_nonneg p.le _)))
  have u := mul_le_mul_of_nonneg_right e (Real.rpow_nonneg hy.le θ)
  rw [mul_assoc (D.factor X x),← Real.rpow_add hy,sub_add_cancel,Real.rpow_one] at u
  linarith only [u]

lemma propagate (w : ℕ → ℝ) (X Y : Finset ℕ) {x : ℕ}
    (hx : x ∈ X) (hp : 0 < w x)
    (credit : D.ρ * w x ≤ ∑ y ∈ Y, w y)
    (h : ∀ y ∈ Y, 0 < w y ∧ w y ≤ w x ∧
      ((1-D.κ)*w x ≤ w y → y ∈ X → Chain.Near D.κ x y)) :
    D.factor X x * (w x)^θ ≤ D.ρ * ∑ y ∈ Y, D.factor X y * (w y)^θ := by
  have g := sum_le_sum (s := Y) fun y hy =>
    D.edge_cost w X hx (h y hy).1 (h y hy).2.1 (h y hy).2.2
  rw [← mul_sum,← mul_sum] at g
  have m := (mul_le_mul_of_nonneg_left credit (D.min_pos.le.trans (D.bounds X x).1)).trans g
  apply (mul_le_mul_iff_right₀ (mul_pos D.pos (Real.rpow_pos_of_pos hp (1-θ)))).mp
  have eq : (w x)^(1-θ) * (w x)^θ = w x := by
    rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have kl := congrArg (fun t => D.ρ * D.factor X x * t) eq
  linarith only [m,kl]

end OPN.Rate
