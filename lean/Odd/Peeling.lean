import Odd.Dispersion

open Finset
noncomputable section
namespace OPN

def scaleLoss (b A c E : ℝ) : ℝ := Real.log (7+E+c) + (2 + A*b)*Real.log 4

def thinIndex (C β : ℝ) :=
  {n : ℕ | opn n ∧ ∃ q ∈ n.primeFactors, ∃ S : Finset ℕ,
    (S.card:ℝ) ≤ C * Real.log (Real.log (L n)) ∧
    L (peeledIndex n q S) ≤ L n ^ β}

lemma opn.log_ge {n : ℕ} (h : opn n) : 1 ≤ L n := by
  obtain ⟨p,hp⟩ := h.special_exists
  have h3 : 3 ≤ n := by
    have := (row_prime hp.1).two_le
    have := Nat.le_of_dvd h.1.pos (row_dvd hp.1)
    have := h.1
    rw [Nat.odd_iff] at this
    omega
  apply le_trans _ (L_le (by decide : 0 < 3) h3)
  unfold L
  norm_num
  rw [← Real.exp_le_exp,Real.exp_log (by norm_num : (0:ℝ) < 3)]
  linarith [Real.exp_one_lt_d9]

lemma power_after_removal {U W c E R : ℝ} {g : ℕ}
    (hc : 0 < c) (hr : 0 < R) (h : U ≤ (7+E+c*W) * R)
    (hu : 2*(7+E)*R ≤ U) {n : ℕ} (hg : W = L g) (gp : 0 < g) (hn : 0 < n) (hU : U = L n) :
    (n:ℝ) ^ (1 / (2*c*R)) ≤ g := by
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < n), ← L_exp gp,Real.exp_le_exp]
  rw [hg] at h
  simp only [← mul_div_assoc,mul_one]
  change L n / _ ≤ _
  rw [← hU,div_le_iff₀ (by positivity)]
  linarith only [h,hu]

lemma small_remnant {U W c E β : ℝ} {D : ℕ → ℝ} {s : ℕ}
    (hc : 0 ≤ c) (he : 0 ≤ E) (hu : 1 ≤ U) (hb : 0 ≤ β)
    (h : U ≤ (7+E+c*W) * amplification D s) (w : W ≤ U ^ β) :
    (1-β) * Real.log U ≤ Real.log (7+E+c) + (2+D (s+1))*Real.log 4 := by
  have x : 0 < U := by linarith
  have a := mul_le_mul_of_nonneg_left (Real.one_le_rpow hu hb)
    (by linarith : 0 ≤ 7+E)
  have y : U ≤ (7+E+c) * U ^ β * amplification D s := h.trans
    (mul_le_mul_of_nonneg_right (by linarith only [a,mul_le_mul_of_nonneg_left w hc])
      (amp_pos _ _).le)
  have z := Real.log_le_log x y
  rw [Real.log_mul (by positivity) (amp_pos ..).ne', Real.log_mul (by positivity)
    (by positivity),Real.log_rpow x,amplification,Real.log_exp] at z
  linarith only [z]

lemma loss_pos {b A c E : ℝ} (hb : 1 < b) (ha : 0 < A) (hc : 0 ≤ c) (he : 0 ≤ E) :
    0 < scaleLoss b A c E := by
  have hp := zero_lt_one.trans hb
  exact add_pos (Real.log_pos (by linarith)) (mul_pos (by positivity)
    (Real.log_pos (by norm_num)))

lemma loss_le {b A c E : ℝ} (hb : 1 < b) (hc : 0 ≤ c) (he : 0 ≤ E) (s : ℕ) :
    Real.log (7+E+c) + (2+A*b^(s+1))*Real.log 4 ≤ scaleLoss b A c E * b^s := by
  have h := one_le_pow₀ (n := s) hb.le
  unfold scaleLoss
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h (Real.log_nonneg (by linarith : 1 ≤ 7+E+c)),
    mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

def tripleBound (D b C β : ℝ) :=
  Real.exp (Real.exp (Real.exp (Real.log (D/(1-β)) / (1-C*Real.log b))))

lemma small_band {C β A b c E : ℝ} (hb : 1 < b) (ha : 0 < A)
    (hc : 0 ≤ c) (he : 0 ≤ E) (hh : C * Real.log b < 1)
    (hl : 0 ≤ β) (hu : β < 1)
    {n : ℕ} (g : ∀ q ∈ n.primeFactors, ∀ S : Finset ℕ,
      L n ≤ (7+E+c*L (peeledIndex n q S)) * amplification (fun s => A*b^s) S.card)
    (h : n ∈ thinIndex C β) : (n:ℝ) ≤ tripleBound (scaleLoss b A c E) b C β := by
  obtain ⟨H,q,hq,S,hs,hw⟩ := h
  have e := (small_remnant hc he H.log_ge hl (g q hq S) hw).trans
    (loss_le hb hc he S.card)
  have hp := lt_of_lt_of_le zero_lt_one H.log_ge
  unfold tripleBound
  rw [← L_exp H.1.pos, Real.exp_le_exp,← Real.exp_log hp,Real.exp_le_exp]
  by_cases hx : 0 < Real.log (L n)
  · rw [← Real.exp_log hx, Real.exp_le_exp,le_div_iff₀ (sub_pos.mpr hh)]
    have k : Real.log (L n) ≤ scaleLoss b A c E / (1-β) * b^S.card := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hu)]
      simpa only [mul_comm (1-β)] using e
    have f := Real.log_le_log hx k
    rw [Real.log_mul (div_pos (loss_pos hb ha hc he) (sub_pos.mpr hu)).ne'
      (pow_pos (zero_lt_one.trans hb) _).ne',Real.log_pow] at f
    linarith only [f,mul_le_mul_of_nonneg_right hs (Real.log_nonneg hb.le)]
  · exact (not_lt.mp hx).trans (Real.exp_pos _).le

end OPN
