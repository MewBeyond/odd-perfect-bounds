import Odd.Contacts

open Finset
noncomputable section
namespace OPN

lemma price_log {w : ℝ} (hw : 0 ≤ w) :
    (1:ℝ)/2 ≤ Real.log (2+w) ∧ Real.log (2+w) ≤ 2+w := by
  constructor
  · have e := Real.log_le_log (by norm_num : (0:ℝ) < 2) (le_add_of_nonneg_right hw)
    linarith only [e,Real.log_two_gt_d9]
  · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

lemma cardinal_price (R : Finset ℕ) (hR : ∀ x ∈ R, 0 < x) :
    (R.card:ℝ) * Real.log (2+weightOf R) ≤ 4 * (2+weightOf R) := by
  let t := 2 + weightOf R
  have w := weight_nn R
  have ht : (0:ℝ) < t := by unfold t; positivity
  let a := Real.log t / 2
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg (by unfold t; linarith)) (by norm_num)
  let X := R.filter (fun x => L x ≤ a)
  have sub : X ⊆ R := filter_subset ..
  have small : (X.card:ℝ)*a ≤ t := by
    have c := count_small X a (fun x hx => hR x (sub hx)) (fun _ h => (mem_filter.mp h).2)
    have g := (Real.add_one_le_exp a)
    refine (mul_le_mul c (by linarith : a ≤ Real.exp a) ha (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,show a+a = Real.log t by unfold a; ring,Real.exp_log ht]
  have large : ((R \ X).card:ℝ)*a ≤ weightOf R := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans (weight_le (show R \ X ⊆ R from sdiff_subset))
    intro x hx
    exact le_of_not_ge fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
  have c : ((R \ X).card:ℝ) + X.card = R.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
  unfold a t at small large
  linarith only [w,large,small,congrArg (fun b => b * Real.log (2+weightOf R)) c]

/-- Conversion from the two-pass inequality to a lower bound on radical height. -/
lemma radical_gain {U w A : ℝ} (hu : 0 < U) (hw : 0 ≤ w) (ha : 0 < A)
    (g : U * Real.log (2+w) ≤ A * (2+w)^2)
    (h : (2*A)^2 ≤ U) : U * Real.log U ≤ 4*A*(2+w)^2 := by
  have e : U ≤ (2*A)*(2+w)^2 := by
    linarith only [g,mul_le_mul_of_nonneg_left (price_log hw).1 hu.le]
  have a := Real.log_le_log (by positivity : 0 < (2*A)^2) h
  have b := Real.log_le_log hu e
  rw [Real.log_pow] at a
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at b
  push_cast at a b
  have c : Real.log U ≤ 4 * Real.log (2+w) := by linarith only [a,b]
  linarith only [g,mul_le_mul_of_nonneg_left c hu.le]

end OPN
