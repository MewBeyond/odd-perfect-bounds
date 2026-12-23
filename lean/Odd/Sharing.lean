import Odd.Compression
import Odd.LogBudget

open Finset
noncomputable section
namespace OPN.Meet

def coverage (θ δ b C : ℝ) : Prop :=
  ∀ {n : ℕ}, opn n → ∀ S : Finset ℕ,
    (omegaN n:ℝ) ≤ C * (b^S.card + (paid δ n S).card) ∧
    (L n)^θ ≤ (7+C*multiplicityCost n S) * Real.exp (C * b^S.card * Real.log 4)

theorem repeated_budget (V : VInput) {θ : ℝ} (ht : 0 < θ) (hi : θ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {b : ℝ}, 1 < b → ∃ C : ℝ, 1 ≤ C ∧ coverage θ δ b C := by
  obtain ⟨D⟩ := Rate.exists_of_V V ht hi
  refine ⟨D.loss,D.loss_pos,fun {b} hb => ?_⟩
  obtain ⟨A,ha,g⟩ := stop_count V D.loss_pos hb
  let t := Forest.toll D.ρ D.minimum
  have tp : 0 < t := Forest.toll_pos D.lt D.min_pos
  let C := max 1 (max (t*A) (t*(2/D.loss)))
  have a : t*A ≤ C := (le_max_left ..).trans (le_max_right ..)
  have c : t ≤ C := (le_mul_of_one_le_right tp.le ha).trans a
  have m : t*(2/D.loss) ≤ C := (le_max_right ..).trans (le_max_right ..)
  have u : 1 ≤ C := le_max_left ..
  refine ⟨C,u,fun {n} H S => ?_⟩
  obtain ⟨q,hq⟩ := H.special_exists
  have v : t * ((stops D.loss n q S).card:ℝ) ≤ C * b^S.card := by
    refine (mul_le_mul_of_nonneg_left (g n q S) tp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right a (pow_nonneg (zero_lt_one.trans hb).le _)
  constructor
  · refine (node_bound H hq D S).trans ?_
    rw [mul_add,mul_add]
    exact add_le_add v (mul_le_mul_of_nonneg_right c (by positivity))
  refine (compress_cost H hq D S).trans (mul_le_mul (add_le_add_left
    (mul_le_mul_of_nonneg_right m (cost_nn ..)) _) ?_ (by positivity)
    (add_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans u) (cost_nn ..))))
  have p := (protected_size H hq D S).trans v
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow,Real.log_exp]
  exact mul_le_mul_of_nonneg_right p (Real.log_nonneg (by norm_num))

theorem overlap_size (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, opn n → (omegaN n:ℝ) ≤ C * b^(shared n).card := by
  obtain ⟨δ,hd,g⟩ := repeated_budget (θ := 1/2) V (by norm_num) (by norm_num)
  obtain ⟨C,hc,a⟩ := g hb
  refine ⟨C,hc,fun {n} H => ?_⟩
  simpa only [paid_empty hd.le,card_empty,Nat.cast_zero,add_zero] using (a H (shared n)).1

def thinShared (D : ℝ) := {n : ℕ | opn n ∧ ((shared n).card:ℝ) ≤ D * L (omegaN n)}

theorem overlap_finite (V : VInput) {D : ℝ} (hd : 0 ≤ D) : (thinShared D).Finite := by
  let b := Real.exp (1/(D+1))
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (by positivity)
  have hbc : D * Real.log b < 1 := by
    unfold b
    rw [Real.log_exp,← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    linarith
  obtain ⟨C,hc,a⟩ := overlap_size V hb
  refine bounded_set _ (u := ceilingSize (Real.exp (Real.log C / (1-D*Real.log b)))) ?_
  rintro n ⟨H,hu⟩
  exact size_in_band (zero_lt_one.trans_le hc) hb hbc H hu (a H)

end OPN.Meet
