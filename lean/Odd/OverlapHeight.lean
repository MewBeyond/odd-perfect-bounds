import Odd.BillSize
import Odd.Peeling

open Finset
noncomputable section
namespace OPN.Meet

def thinCost (D β : ℝ) := {n : ℕ | opn n ∧ ∃ S : Finset ℕ,
    (S.card:ℝ) ≤ D * Real.log (Real.log (L n)) ∧ multiplicityCost n S ≤ (L n)^β}

lemma small_cost {β θ U W C b : ℝ} {s : ℕ} (hc : 1 ≤ C) (hb : 1 < b)
    (hu : 1 ≤ U) (hp : 0 ≤ β) (hw : W ≤ U^β)
    (h : U^θ ≤ (7+C*W) * Real.exp (C * b^s * Real.log 4)) :
    (θ-β) * Real.log U ≤ (Real.log (7+C) + C * Real.log 4) * b^s := by
  have a := zero_lt_one.trans_le hu
  have c := zero_lt_one.trans_le hc
  have w : 7+C*W ≤ (7+C)*U^β := by
    linarith only [Real.one_le_rpow hu hp,mul_le_mul_of_nonneg_left hw c.le]
  have g := Real.log_le_log (Real.rpow_pos_of_pos a θ)
    (h.trans (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le))
  rw [Real.log_rpow a,Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity),Real.log_rpow a,Real.log_exp] at g
  linarith only [g,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=s) hb.le)
    (Real.log_nonneg (show 1 ≤ 7+C by linarith only [hc]))]

lemma damped {D β θ K b : ℝ} (hh : D * Real.log b < 1) (hb : 1 < b)
    (u : β < θ) (p : 0 < K)
    {n s : ℕ} (H : opn n) (hs : (s:ℝ) ≤ D * Real.log (Real.log (L n)))
    (e : (θ-β) * Real.log (L n) ≤ K * b^s) :
    (n:ℝ) ≤ Real.exp (Real.exp (Real.exp (Real.log (K/(θ-β)) / (1-D*Real.log b)))) := by
  have hp := zero_lt_one.trans_le H.log_ge
  rw [← L_exp H.1.pos,Real.exp_le_exp,← Real.exp_log hp,Real.exp_le_exp]
  by_cases hx : 0 < Real.log (L n)
  · rw [← Real.exp_log hx, Real.exp_le_exp,le_div_iff₀ (sub_pos.mpr hh)]
    have k : Real.log (L n) ≤ K / (θ-β) * b^s := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr u)]
      simpa only [mul_comm (θ-β)] using e
    have f := Real.log_le_log hx k
    rw [Real.log_mul (div_pos p (sub_pos.mpr u)).ne'
      (pow_pos (zero_lt_one.trans hb) _).ne',Real.log_pow] at f
    linarith only [f,mul_le_mul_of_nonneg_right hs (Real.log_nonneg hb.le)]
  exact (not_lt.mp hx).trans (Real.exp_pos _).le

theorem diffuse (V : VInput) {D β : ℝ} (hd : 0 ≤ D) (hu : 0 ≤ β) (hi : β < 1) :
    (thinCost D β).Finite := by
  have hb := base_gt hd
  have hh : D * Real.log (base D) < 1 := by
    rw [base,Real.log_exp,← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    linarith
  let θ := (1+β)/2
  have a : β < θ := by unfold θ; linarith
  have b : θ < 1 := by unfold θ; linarith
  obtain ⟨_,_,g⟩ := repeated_budget V (hu.trans_lt a) b
  obtain ⟨C,c,m⟩ := g hb
  let K := Real.log (7+C) + C*Real.log 4
  have p : 0 < K := add_pos (Real.log_pos (by linarith only [c]))
    (mul_pos (zero_lt_one.trans_le c) (Real.log_pos (by norm_num)))
  refine bounded_set _ (u := Real.exp (Real.exp (Real.exp (Real.log (K/(θ-β)) /
    (1-D*Real.log (base D)))))) ?_
  rintro n ⟨H,S,hs,hw⟩
  exact damped hh hb a p H hs (small_cost c hb H.log_ge hu hw (m H S).2)

end OPN.Meet
