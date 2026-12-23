import Odd.Profile
import Odd.Consequences

open Finset
noncomputable section
namespace OPN

def lowSupport (n s : ℕ) : Prop :=
  (∃ q ∈ n.primeFactors, omegaN (componentIndex n q) ≤ s) ∨
  (∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ (misses n r).card + n.factorization r ≤ s)

def ceilingSize (K : ℝ) := Real.exp (7 * Real.exp (K * Real.log 4))

lemma opn.kpos {n : ℕ} (H : opn n) : 0 < omegaN n := by
  obtain ⟨q,hq⟩ := H.special_exists
  exact card_pos.mpr ⟨q,hq.1⟩

lemma opn.universal {n : ℕ} (H : opn n) : L n ≤ 7 * (4:ℝ) ^ omegaN n := by
  have z := Table.profile_number H.1 (by decide : 2 ≤ 2) H.2
  have p : 0 ≤ L 2 := L_nonneg _
  have h : ∏ q ∈ n.primeFactors, 4 * (n.factorization q:ℝ) / (n.factorization q + (1:ℝ))
      ≤ ∏ _ ∈ n.primeFactors, (4:ℝ) := by
    apply prod_le_prod (fun _ _ => by positivity)
    intro q _
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [prod_const] at h
  exact (le_trans (by linarith only [p] : L n ≤ L n + L 2 + 6) z).trans
    (mul_le_mul (by linarith only [L_two]) h
      (prod_nonneg (fun _ _ => by positivity)) (by norm_num))

lemma opn.of_k_bound {n : ℕ} (H : opn n) {K : ℝ} (h : (omegaN n:ℝ) ≤ K) :
    (n:ℝ) ≤ ceilingSize K := by
  unfold ceilingSize
  rw [← L_exp H.1.pos, Real.exp_le_exp]
  refine H.universal.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h h4)
  rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)] at e

lemma Estimates.low {T : ℕ → ℝ} (g : Estimates T) (mon : Monotone T)
    {n s : ℕ} (H : opn n) (hl : lowSupport n s) :
    (omegaN n:ℝ) ≤ (2+s) + T (1+s) := by
  rcases hl with ⟨q,hq,he⟩|⟨r,hr,h3,he⟩
  · exact (g.index H hq).trans (add_le_add (le_add_of_nonneg_right (by positivity))
      (mon (by omega)))
  · have h1 : ((misses n r).card:ℝ) ≤ s := Nat.cast_le.mpr (by omega)
    exact (g.sublength H hr h3).trans (add_le_add (by linarith only [h1]) (mon (by omega)))

theorem effective_size (B : BInput) {n s : ℕ} (H : opn n) (h : lowSupport n s) :
    (n:ℝ) ≤ ceilingSize (2+s+effectiveCount (1+s)) :=
  H.of_k_bound ((effective_estimates B).low effective_mono H h)

lemma bounded_set (X : Set ℕ) {u : ℝ} (h : ∀ n ∈ X, (n:ℝ) ≤ u) : X.Finite := by
  refine (Set.finite_Iic ⌊u⌋₊).subset ?_
  intro n hn
  exact Nat.le_floor (h n hn)

theorem effective_finite (B : BInput) (s : ℕ) :
    {n : ℕ | opn n ∧ lowSupport n s}.Finite :=
  bounded_set _ fun _ hn => effective_size B hn.1 hn.2

end OPN
