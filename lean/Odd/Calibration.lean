import Odd.Depth

open Finset
noncomputable section
namespace OPN

structure Rate (θ : ℝ) where
  κ : ℝ
  M : ℕ
  ρ : ℝ
  lo : 0 < θ
  hi : θ < 1
  step : 0 < κ
  small : κ ≤ 0.01
  short : Chain.Short κ M
  positive : 0.99 < ρ
  lt : ρ < 1
  slope : (1-κ)^(1-θ) ≤ ρ^(2*(M+2))

namespace Rate

variable {θ : ℝ}

theorem exists_of_V (V : VInput) (h : 0 < θ) (u : θ < 1) : Nonempty (Rate θ) := by
  obtain ⟨κ,k,sm,M,hM⟩ := Chain.finite_slope V
  let n := 2*(M+2)
  let r := (1-κ)^((1-θ)/(n:ℝ))
  have nc : 0 < (n:ℝ) := by unfold n; positivity
  have p : 0 < 1-κ := by linarith
  have v : 0 < r := Real.rpow_pos_of_pos p _
  have r1 : r < 1 := Real.rpow_lt_one p.le (by linarith) (div_pos (sub_pos.mpr u) nc)
  let ρ := (99+r)/100
  have r2 : 0.99 < ρ := by unfold ρ; linarith
  have r3 : ρ < 1 := by unfold ρ; linarith
  refine ⟨⟨κ,M,ρ,h,u,k,sm,hM,r2,r3,?_⟩⟩
  have e : r^n = (1-κ)^(1-θ) := by
    rw [← Real.rpow_natCast]
    unfold r
    rw [← Real.rpow_mul p.le,div_mul_cancel₀ _ nc.ne']
  rw [← e]
  exact pow_le_pow_left₀ v.le (by unfold ρ; linarith) _

variable (D : Rate θ)

def loss := (1-D.ρ)/10
lemma pos : 0 < D.ρ := lt_trans (by norm_num) D.positive
lemma loss_pos : 0 < D.loss := by unfold loss; linarith only [D.lt]
lemma loss_small : D.loss ≤ 0.001 := by unfold loss; linarith only [D.positive]

def minimum := D.ρ^(2*(D.M+1))
def factor (X : Finset ℕ) (x : ℕ) := D.ρ^(2*Chain.level D.κ D.M X x)

lemma min_pos : 0 < D.minimum := pow_pos D.pos _
lemma bounds (X : Finset ℕ) (x : ℕ) : D.minimum ≤ D.factor X x ∧ D.factor X x ≤ 1 :=
  ⟨pow_le_pow_of_le_one D.pos.le D.lt.le (Nat.mul_le_mul_left 2 (Chain.level_bound D.short X x)),
    pow_le_one₀ D.pos.le D.lt.le⟩

lemma near_price {x y : ℕ} {X : Finset ℕ}
    (hx : x ∈ X) (hn : y ∈ X → Chain.Near D.κ x y) :
    D.factor X x ≤ D.ρ^2 * D.factor X y := by
  unfold factor
  rw [← pow_add]
  have := Chain.level_step D.short hx hn
  exact pow_le_pow_of_le_one D.pos.le D.lt.le (by omega)

lemma far_price (X : Finset ℕ) (y : ℕ) : (1-D.κ)^(1-θ) ≤ D.ρ^2 * D.factor X y := by
  refine D.slope.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (D.bounds X y).1 (sq_nonneg _)))
  unfold minimum
  rw [← pow_add,show 2*(D.M+2)=2+2*(D.M+1) by omega]

end Rate

end OPN
