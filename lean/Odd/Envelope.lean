import Odd.Layer
import Odd.TwoPass

open Finset
noncomputable section
namespace OPN

/-- A tail estimate in which the multiplier of the mixed term is fixed
before the cutoff for the moderate rows is chosen. -/
theorem layered_bound (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A J : ℝ, 0 < A ∧ 0 < J ∧ ∀ {τ : ℝ}, 0 < τ →
      ∃ F : ℝ, 0 < F ∧ ∀ {n q : ℕ}, opn n → q ∈ n.primeFactors →
      ∀ S : Finset ℕ, ∀ s : ℕ, S.card ≤ s →
      L n ≤ (13 + 3 * ((receivers n q S).card * (τ*W n q S) +
        (1+F*b^(s+1)) * (6*W n q S))) *
        amplification (fun x => A*b^x) (s+⌈J*b^(s+1)⌉₊) := by
  obtain ⟨A,ha,g⟩ := subexp_spread V hb
  obtain ⟨J,hj,u⟩ := sparse_bound V hb
  refine ⟨A,J,ha,hj,?_⟩
  intro τ hτ
  obtain ⟨F,hf,c⟩ := moderate_count_rows V hτ hb
  refine ⟨F,hf,?_⟩
  intro n q H hq S s hs
  have m : b^(S.card+1) ≤ b^(s+1) := pow_le_pow_right₀ hb.le (Nat.add_le_add_right hs 1)
  have r : (S ∪ heavy n q S (6*W n q S)).card ≤ s+⌈J*b^(s+1)⌉₊ := by
    have j := (u H hq S).trans (mul_le_mul_of_nonneg_left m hj.le)
    refine (card_union_le ..).trans (Nat.add_le_add hs ?_)
    exact Nat.cast_le (α := ℝ) |>.mp (j.trans (Nat.le_ceil _))
  have w := W_nonneg n q S
  have be := (c H hq S).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left m hf.le))
  have hd := H.level_change hq S (mul_nonneg hτ.le w) (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) w)
  have hb0 := zero_lt_one.trans hb
  refine (g H hq (S ∪ heavy n q S (6*W n q S))).trans ?_
  refine mul_le_mul ?_ (amp_mono (D := fun x => A*b^x)
      (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le h) ha.le) r)
    (amp_pos ..).le (by positivity)
  linarith only [hd,mul_le_mul_of_nonneg_right be (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) w)]

theorem arbitrary_weight (V : VInput) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n q : ℕ}, opn n → q ∈ n.primeFactors →
      ∀ S : Finset ℕ, S.card ≤ s →
      L n ≤ A*(2+W n q S) + ε * W n q S * (receivers n q S).card := by
  obtain ⟨A,J,_,_,g⟩ := layered_bound V (by norm_num : (1:ℝ) < 2)
  let K := amplification (fun x => A*2^x) (s+⌈J*2^(s+1)⌉₊)
  have hk : 0 < K := amp_pos ..
  let τ := ε/(3*K)
  have ht : 0 < τ := by unfold τ; positivity
  have e : τ*(3*K) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨F,hf,r⟩ := g ht
  let d := 1+F*2^(s+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(13+18*d)*K,by positivity,?_⟩
  intro n q H hq S hs
  have h : L n ≤ (13+3*((receivers n q S).card * (τ*W n q S) + d * (6*W n q S))) * K :=
    r H hq S s hs
  have j := W_nonneg n q S
  linarith only [h,congrArg (fun x => x * W n q S * (receivers n q S).card) e,
    mul_nonneg j hk.le,mul_nonneg hd.le hk.le,hk.le]

end OPN
