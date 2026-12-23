import Odd.UniformSize

open Finset
noncomputable section
namespace OPN

def logClass (C : ℝ) := {n : ℕ | opn n ∧ ∃ s, lowSupport n s ∧ (s:ℝ) ≤ C * L (omegaN n)}

def uniformFactor (b A : ℝ) := 2 + (b-1)⁻¹ + A*b

def explicitFactor := uniformFactor 2.9 1 + Real.exp (3 * cutoff)

lemma absorb_linear {b : ℝ} (hb : 1 < b) (s : ℕ) :
    (2:ℝ) + s ≤ (2 + (b-1)⁻¹) * b^s := by
  have e := one_add_mul_sub_le_pow (by linarith only [hb] : -1 ≤ b) s
  have g : (s:ℝ) ≤ (b-1)⁻¹ * b^s := by
    rw [le_inv_mul_iff₀ (by linarith : 0 < b-1)]
    linarith only [e]
  linarith only [g,one_le_pow₀ (n := s) hb.le]

lemma factor_pos {b A : ℝ} (hb : 1 < b) (ha : 0 < A) : 0 < uniformFactor b A := by
  unfold uniformFactor
  have := sub_pos.mpr hb
  have := zero_lt_one.trans hb
  positivity

lemma explicit_pos : 0 < explicitFactor :=
  add_pos (factor_pos (by norm_num) (by norm_num)) (Real.exp_pos _)

lemma effective_budget (B : BInput) {n s : ℕ} (H : opn n) (h : lowSupport n s) :
    (omegaN n:ℝ) ≤ explicitFactor * (2.9:ℝ)^s := by
  have z := (effective_estimates B).low effective_mono H h
  unfold effectiveCount at z
  rw [add_comm 1 s,pow_succ] at z
  unfold explicitFactor uniformFactor
  have hb : (1:ℝ) < 2.9 := by norm_num
  linarith only [z,absorb_linear hb s,mul_le_mul_of_nonneg_left
    (one_le_pow₀ (n := s) hb.le) (Real.exp_pos (3*cutoff)).le]

lemma variable_budget {A b : ℝ} (ha : 0 < A) (hb : 1 < b)
    (g : Estimates (fun t => A * b^t))
    {n s : ℕ} (H : opn n) (h : lowSupport n s) :
    (omegaN n:ℝ) ≤ uniformFactor b A * b^s := by
  have z := g.low (fun _ _ e => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le e) ha.le) H h
  rw [add_comm 1 s,pow_succ] at z
  unfold uniformFactor
  linarith only [z,absorb_linear hb s]

lemma size_in_band {D b C : ℝ} (hd : 0 < D) (hb : 1 < b) (hc : C * Real.log b < 1)
    {n s : ℕ} (H : opn n) (hs : (s:ℝ) ≤ C * L (omegaN n))
    (hk : (omegaN n:ℝ) ≤ D * b^s) :
    (n:ℝ) ≤ ceilingSize (Real.exp (Real.log D / (1-C*Real.log b))) := by
  apply H.of_k_bound
  rw [← L_exp H.kpos, Real.exp_le_exp,le_div_iff₀ (sub_pos.mpr hc)]
  have h := Real.log_le_log (show (0:ℝ) < omegaN n by exact_mod_cast H.kpos) hk
  have h0 := zero_lt_one.trans hb
  rw [Real.log_mul hd.ne' (pow_pos h0 s).ne',Real.log_pow] at h
  change L (omegaN n) ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_right hs (Real.log_nonneg hb.le)]

theorem effective_log_size (B : BInput) {C : ℝ} (hc : C * Real.log 2.9 < 1)
    {n : ℕ} (hn : n ∈ logClass C) :
    (n:ℝ) ≤ ceilingSize (Real.exp (Real.log explicitFactor / (1-C*Real.log 2.9))) := by
  obtain ⟨H,s,h,hs⟩ := hn
  exact size_in_band explicit_pos (by norm_num) hc H hs (effective_budget B H h)

theorem effective_log_finite (B : BInput) {C : ℝ} (hc : C * Real.log 2.9 < 1) :
    (logClass C).Finite :=
  bounded_set _ fun _ hn => effective_log_size B hc hn

theorem subexp_log_finite (V : VInput) {C : ℝ} (hc : 0 ≤ C) : (logClass C).Finite := by
  let b := Real.exp (1/(C+1))
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (by positivity)
  have hbc : C * Real.log b < 1 := by
    rw [show b = Real.exp (1/(C+1)) from rfl, Real.log_exp,← mul_div_assoc,mul_one,
      div_lt_one (by positivity)]
    linarith
  obtain ⟨A,ha,g⟩ := subexp_estimates V hb
  refine bounded_set _ (u := ceilingSize (Real.exp (Real.log (uniformFactor b A) /
    (1 - C * Real.log b)))) ?_
  rintro n ⟨H,s,h,hs⟩
  exact size_in_band (factor_pos hb ha) hb hbc H hs (variable_budget ha hb g H h)

end OPN
