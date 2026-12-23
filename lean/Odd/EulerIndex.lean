import Odd.UniformSize

open Finset
noncomputable section
namespace OPN

lemma perfect_iff (n : ℕ) : opn n ↔ Odd n ∧ n.Perfect := by
  unfold opn
  apply and_congr_right
  intro h
  rw [ArithmeticFunction.sigma_one_apply,Nat.perfect_iff_sum_divisors_eq_two_mul h.pos]

def eulerIndex (p a m : ℕ) := ArithmeticFunction.sigma 1 (m^2) / p^a

variable {n p a m : ℕ}

lemma identify_index (H : opn n) (hp : p.Prime) (ha : Odd a) (hc : p.Coprime m)
    (e : n = p^a * m^2) :
    special n p ∧ componentIndex n p = eulerIndex p a m := by
  have hn := H.1.pos
  have hm : m^2 ≠ 0 := by intro g; rw [e,g,mul_zero] at hn; omega
  have pow : n.factorization p = a := by
    rw [e,Nat.factorization_mul (pow_pos hp.pos _).ne' hm,hp.factorization_pow,
      Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (hc.pow_right 2)),add_zero]
  refine ⟨⟨Nat.mem_primeFactors.mpr ⟨hp,?_,hn.ne'⟩,pow ▸ ha⟩,?_⟩
  · rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.pos.ne') _
  · have r : rest n p = m^2 := by
      rw [rest,powerPart,pow,e,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    rw [componentIndex,r,powerPart,pow,eulerIndex]

lemma explicit_euler_bound {T : ℕ → ℝ} (g : Estimates T) (mon : Monotone T)
    (odd : Odd n) (perf : n.Perfect) (hp : p.Prime) (ha : Odd a) (hc : p.Coprime m)
    (e : n = p^a * m^2) {s : ℕ} (hi : omegaN (eulerIndex p a m) ≤ s) :
    (n:ℝ) ≤ ceilingSize (1 + T (1+s)) := by
  have H := (perfect_iff n).mpr ⟨odd,perf⟩
  obtain ⟨sp,ix⟩ := identify_index H hp ha hc e
  apply H.of_k_bound
  have h := g.euler H sp
  rw [ix] at h
  exact h.trans (add_le_add le_rfl (mon (Nat.add_le_add_left hi _)))

theorem bounded_euler (B : BInput) (odd : Odd n) (perf : n.Perfect)
    (hp : p.Prime) (ha : Odd a) (hc : p.Coprime m) (e : n = p^a * m^2)
    {s : ℕ} (hi : omegaN (eulerIndex p a m) ≤ s) :
    (n:ℝ) ≤ ceilingSize (1 + effectiveCount (1+s)) :=
  explicit_euler_bound (effective_estimates B) effective_mono odd perf hp ha hc e hi

theorem bounded_euler_V (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n p a m s : ℕ}, Odd n → n.Perfect → p.Prime → Odd a →
      p.Coprime m → n = p^a * m^2 → omegaN (eulerIndex p a m) ≤ s →
      (n:ℝ) ≤ ceilingSize (1 + A * b^(1+s)) := by
  obtain ⟨A,ha,g⟩ := subexp_estimates V hb
  exact ⟨A,ha,fun odd perf hp h hc e hi => explicit_euler_bound g
    (fun _ _ k => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le k) ha.le)
    odd perf hp h hc e hi⟩

theorem no_exclusions (B : BInput) (s : ℕ) :
    ∃ M : ℕ, ∀ n p a m : ℕ, Odd n → n.Perfect → p.Prime → p.Coprime m →
      a % 4 = 1 → n = p^a * m^2 →
      (ArithmeticFunction.sigma 1 (m^2) / p^a).primeFactors.card ≤ s → n ≤ M := by
  refine ⟨⌊ceilingSize (1 + effectiveCount (1+s))⌋₊,?_⟩
  intro n p a m odd perf hp hc ha e hi
  exact Nat.le_floor (bounded_euler B odd perf hp (Nat.odd_iff.mpr (by omega)) hc e hi)

end OPN
