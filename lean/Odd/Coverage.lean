import Odd.ManyLengths
import Odd.LogBudget

open Finset
noncomputable section
namespace OPN

lemma volume_le {n : ℕ} {R : Finset ℕ} (H : opn n) (hR : oddPrimes R) {T : ℕ → ℝ}
    (mono : Monotone T) (g : ∀ S, (signatures S).Finite ∧ ((signatures S).ncard:ℝ) ≤ T S.card) :
    (volume n R:ℝ) ≤ T (price n R) := by
  obtain ⟨hf,h⟩ := g (targets n R)
  refine (Nat.cast_le.mpr (assign_lengths hf ?_)).trans (h.trans (mono (H.target_card hR)))
  intro q hq d hd
  exact ⟨row_prime hq,(lengths_spec.mp (mem_filter.mp hd).1).2,H.selected_support hq hd⟩

theorem effective_volume (B : BInput) {n : ℕ} {R : Finset ℕ} (H : opn n) (hR : oddPrimes R) :
    (volume n R:ℝ) ≤ effectiveCount (price n R) :=
  volume_le H hR effective_mono (effective_signatures B)

theorem subexp_volume (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ} {R : Finset ℕ}, opn n → oddPrimes R →
      (volume n R:ℝ) ≤ A * b^(price n R) := by
  obtain ⟨A,ha,g⟩ := subexp_signatures V hb
  exact ⟨A,ha,fun H hr => volume_le H hr
    (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le h) ha.le) g⟩

def coveredPart (n : ℕ) (R : Finset ℕ) (η θ : ℝ) :=
  η*(omegaN n:ℝ)^θ + (missed n R).card ≤ (omegaN n:ℝ)

def coveredClass (C η θ : ℝ) :=
  {n : ℕ | opn n ∧ ∃ R : Finset ℕ, oddPrimes R ∧ coveredPart n R η θ ∧
    (price n R:ℝ) ≤ C * L (omegaN n)}

lemma covered_size {n : ℕ} {R : Finset ℕ} {D C η θ b : ℝ}
    (H : opn n) (hr : oddPrimes R) (hc : coveredPart n R η θ) (hp : (price n R:ℝ) ≤ C * L (omegaN n))
    (he : 0 < η) (hd : 0 < D) (hb : 1 < b) (h : C*Real.log b < θ)
    (g : (volume n R:ℝ) ≤ D * b^(price n R)) :
    (n:ℝ) ≤ ceilingSize (Real.exp (Real.log (D / η) / (θ-C*Real.log b))) := by
  have v := Nat.cast_le (α := ℝ) |>.mpr (volume_cover (n := n) hr)
  rw [Nat.cast_add] at v
  have nk : 0 < (omegaN n : ℝ) := by exact_mod_cast H.kpos
  have h1 : (omegaN n:ℝ)^θ ≤ (D/η) * b^price n R := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    unfold coveredPart at hc
    linarith only [hc,v,g]
  have j := Real.log_le_log (Real.rpow_pos_of_pos nk θ) h1
  rw [Real.log_rpow nk, Real.log_mul (div_pos hd he).ne'
    (pow_pos (zero_lt_one.trans hb) _).ne',Real.log_pow] at j
  apply H.of_k_bound
  rw [← L_exp H.kpos,Real.exp_le_exp, le_div_iff₀ (sub_pos.mpr h)]
  unfold L at hp ⊢
  linarith only [j,mul_le_mul_of_nonneg_right hp (Real.log_nonneg hb.le)]

theorem effective_covered_size (B : BInput) {C η θ : ℝ} (he : 0 < η) (h : C * Real.log 2.9 < θ)
    {n : ℕ} (hn : n ∈ coveredClass C η θ) :
    (n:ℝ) ≤ ceilingSize (Real.exp (Real.log ((Real.exp (3*cutoff)+1) / η) /
      (θ-C*Real.log 2.9))) := by
  obtain ⟨H,R,hr,hh,hp⟩ := hn
  have e := effective_volume B H hr
  apply covered_size H hr hh hp he (by positivity) (by norm_num) h
  unfold effectiveCount at e
  have g := one_le_pow₀ (n := price n R) (by norm_num : (1:ℝ) ≤ 2.9)
  linarith only [e,mul_le_mul_of_nonneg_left g (Real.exp_pos (3*cutoff)).le]

theorem effective_covered_finite (B : BInput) {C η θ : ℝ} (he : 0 < η) (h : C * Real.log 2.9 < θ) :
    (coveredClass C η θ).Finite :=
  bounded_set _ fun _ hn => effective_covered_size B he h hn

theorem subexp_covered_finite (V : VInput) {C η θ : ℝ} (he : 0 < η) (ht : 0 < θ) (hc : 0 ≤ C) :
    (coveredClass C η θ).Finite := by
  let b := Real.exp (θ/(C+1))
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (by positivity)
  have hbc : C * Real.log b < θ := by
    rw [show b = Real.exp (θ/(C+1)) from rfl, Real.log_exp,← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨A,ha,g⟩ := subexp_volume V hb
  refine bounded_set _ (u := ceilingSize (Real.exp (Real.log (A/η) /
    (θ - C * Real.log b)))) ?_
  rintro n ⟨H,R,hr,hh,hp⟩
  exact covered_size H hr hh hp he ha hb hbc (g H hr)

end OPN
