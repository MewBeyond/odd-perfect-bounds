import Odd.Exceptional
import Odd.PrimeMass
import Odd.Peeling

open Finset
noncomputable section
namespace OPN

lemma amp_mono {D : ℕ → ℝ} (mono : Monotone D) : Monotone (amplification D) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mono (Nat.add_le_add_right h 1))) (Real.log_nonneg (by norm_num)))

def secondPrice (D : ℕ → ℝ) (E c d f : ℝ) (r : ℕ) :=
  (7+E+c+4*c*(d+f))*amplification D r

lemma combine_cost {D : ℕ → ℝ} (r : ℕ) {E c d f w m : ℝ}
    (he : 0 ≤ E) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hw : 0 ≤ w)
    (h : m * Real.log (2+w) ≤ 4 * (2+w)) :
    (7+E+c*(1 + m*(d+f*w))) * amplification D r * Real.log (2+w) ≤
    secondPrice D E c d f r * (2+w)^2 := by
  have a : d+f*w ≤ (d+f)*(2+w) := by linarith only [hd,hf,mul_nonneg hd hw]
  have b : Real.log (2+w) ≤ (2+w)^2 := by
    linarith only [(price_log hw).2,hw,sq_nonneg w]
  have e := mul_le_mul h a (by positivity) (by positivity)
  have z : (7+E+c*(1 + m*(d+f*w))) * Real.log (2+w) ≤
      (7+E+c+4*c*(d+f)) * (2+w)^2 := by
    linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 7+E+c),
      mul_le_mul_of_nonneg_left e hc]
  unfold secondPrice
  linarith only [mul_le_mul_of_nonneg_right z (amp_pos D r).le]

def Radial (A : ℕ → ℝ) : Prop :=
  ∀ {n q}, opn n → q ∈ n.primeFactors → ∀ S : Finset ℕ,
    let w := W n q S
    L n * Real.log (2+w) ≤ A S.card * (2+w)^2 ∧
    ((2*A S.card)^2 ≤ L n → L n * Real.log (L n) ≤ 4*A S.card * (2+w)^2)

lemma radial_from {E c d f : ℝ} {D : ℕ → ℝ} (J : ℕ → ℕ)
    (he : 0 ≤ E) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (mono : Monotone D)
    (a : ∀ {n q}, opn n → q ∈ n.primeFactors → ∀ S : Finset ℕ,
      L n ≤ (7+E+c*L (peeledIndex n q S)) * amplification D S.card)
    (b : ∀ {n q}, opn n → q ∈ n.primeFactors → ∀ S : Finset ℕ,
      (heavy n q S (d+f*W n q S)).card ≤ J S.card) :
    Radial (fun s => secondPrice D E c d f (s+J s)) := by
  intro n q H hq S
  let t := d + f*W n q S
  let T := S ∪ heavy n q S t
  have hw := W_nonneg n q S
  have ht : 0 ≤ t := by unfold t; positivity
  have hT : T.card ≤ S.card + J S.card :=
    (card_union_le ..).trans (Nat.add_le_add_left (b H hq S) _)
  have g := (a H hq T).trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.residual_cost hq S ht) hc))
    (amp_mono mono hT) (amp_pos ..).le (by positivity))
  have k := cardinal_price (receivers n q S) fun _ hx => (receiver_prime hx).pos
  have p := le_trans (mul_le_mul_of_nonneg_right g
    (Real.log_nonneg (by linarith : 1 ≤ 2+W n q S)))
    (combine_cost _ he hc hd hf hw k)
  refine ⟨p,radical_gain (zero_lt_one.trans_le H.log_ge) hw ?_ p⟩
  exact mul_pos (by positivity) (amp_pos ..)

def radCost (s : ℕ) :=
  secondPrice largeCount (Real.exp (3*cutoff)) (10^8) (2*cutoff) 20 (s+2^(s+1))

def radVariable (A J b : ℝ) (s : ℕ) :=
  secondPrice (fun t => A*b^t) 0 3 0 6 (s+⌈J*b^(s+1)⌉₊)

theorem effective_radical (B : BInput) : Radial radCost :=
  radial_from (D := largeCount) (fun s => 2^(s+1))
    (Real.exp_pos (3*cutoff)).le (by norm_num) (mul_nonneg (by norm_num) cutoff_pos.le)
    (by norm_num)
    (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (show (1:ℝ) ≤ 2.899 by norm_num) h) (by positivity))
    (fun H hq S => effective_spread B H hq S) (fun H hq S => high_bound B H hq S)

theorem subexp_radical (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A J : ℝ, 0 < A ∧ 0 < J ∧ Radial (radVariable A J b) := by
  obtain ⟨A,ha,g⟩ := subexp_spread V hb
  obtain ⟨J,hj,z⟩ := sparse_bound V hb
  refine ⟨A,J,ha,hj,radial_from (D := fun t => A*b^t) (fun s => ⌈J*b^(s+1)⌉₊)
    le_rfl (by norm_num) le_rfl (by norm_num)
    (fun _ _ e => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le e) ha.le) ?_ ?_⟩
  · intro n q H hq S
    simpa only [add_zero] using g H hq S
  intro n q H hq S
  rw [zero_add]
  exact Nat.cast_le (α := ℝ) |>.mp ((z H hq S).trans (Nat.le_ceil _))

end OPN
