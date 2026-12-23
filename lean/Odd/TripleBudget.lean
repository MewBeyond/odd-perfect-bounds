import Odd.Peeling
import Odd.LogBudget

open Finset
noncomputable section
namespace OPN

def explicitLoss := scaleLoss 2.899 (10^13) (10^8) (Real.exp (3*cutoff))

theorem effective_peeled (B : BInput) {n q : ℕ} (H : opn n) (hq : q ∈ n.primeFactors)
    (S : Finset ℕ)
    (h : 2 * (7 + Real.exp (3*cutoff)) * amplification largeCount S.card ≤ L n) :
    (n:ℝ) ^ (1 / (2 * 10^8 * amplification largeCount S.card)) ≤ peeledIndex n q S :=
  power_after_removal (by norm_num) (amp_pos _ _) (effective_spread B H hq S) h
    rfl (stripped_pos ..) H.1.pos rfl

theorem subexp_peeled (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n q : ℕ}, opn n → q ∈ n.primeFactors → ∀ S : Finset ℕ,
      14 * amplification (fun s => A*b^s) S.card ≤ L n →
      (n:ℝ) ^ (1 / (6 * amplification (fun s => A*b^s) S.card)) ≤ peeledIndex n q S := by
  obtain ⟨A,ha,g⟩ := subexp_spread V hb
  refine ⟨A,ha,?_⟩
  intro n q H hq S h
  have z : L n ≤ (7+0+3*L (peeledIndex n q S)) *
      amplification (fun s => A*b^s) S.card := by simpa using g H hq S
  rw [show (6:ℝ) = 2*3 by norm_num]
  exact power_after_removal (E := 0) (by norm_num) (amp_pos _ _)
    z (by norm_num; exact h) rfl (stripped_pos ..) H.1.pos rfl

theorem effective_thin_size (B : BInput) {C β : ℝ} (hc : C * Real.log 2.899 < 1)
    (hl : 0 ≤ β) (hu : β < 1) {n : ℕ} (h : n ∈ thinIndex C β) :
    (n:ℝ) ≤ tripleBound explicitLoss 2.899 C β :=
  small_band (A := 10^13) (c := 10^8) (E := Real.exp (3*cutoff)) (by norm_num)
    (by norm_num) (by norm_num) (Real.exp_pos _).le hc hl hu
    (fun _ hq S => effective_spread B h.1 hq S) h

theorem effective_thin_finite (B : BInput) {C β : ℝ} (hc : C * Real.log 2.899 < 1)
    (hl : 0 ≤ β) (hu : β < 1) : (thinIndex C β).Finite :=
  bounded_set _ fun _ h => effective_thin_size B hc hl hu h

theorem subexp_thin_finite (V : VInput) {C β : ℝ} (hc : 0 ≤ C)
    (hl : 0 ≤ β) (hu : β < 1) : (thinIndex C β).Finite := by
  let b := Real.exp (1/(C+1))
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (by positivity)
  have hbc : C * Real.log b < 1 := by
    rw [show b = Real.exp (1/(C+1)) from rfl, Real.log_exp,← mul_div_assoc,mul_one,
      div_lt_one (by positivity)]
    linarith
  obtain ⟨A,ha,g⟩ := subexp_spread V hb
  refine bounded_set _ (u := tripleBound (scaleLoss b A 3 0) b C β) fun n h => ?_
  exact small_band hb ha (by norm_num) (by norm_num) hbc hl hu
    (fun _ hq S => by simpa using g h.1 hq S) h

end OPN
