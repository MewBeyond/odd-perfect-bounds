import Odd.Gather
import Odd.EffectiveCount
import Odd.Leakage

open Finset
noncomputable section
namespace OPN

/-- The conclusions about actual integers, stated once to keep the two inputs separate. -/
structure Estimates (T : ℕ → ℝ) : Prop where
  divisor : ∀ n, ((thick n).card:ℝ) ≤ T (omegaN (ArithmeticFunction.sigma 1 n))
  index : ∀ {n q}, opn n → q ∈ n.primeFactors →
    (omegaN n:ℝ) ≤ 2 + T (1 + omegaN (componentIndex n q))
  indexSharp : ∀ {n q}, opn n → q ∈ n.primeFactors →
    (∀ x ∈ n.primeFactors.erase q, 2 ≤ n.factorization x) →
    (omegaN n:ℝ) ≤ 1 + T (1 + omegaN (componentIndex n q))
  sublength : ∀ {n r}, opn n → Nat.Prime r → 3 ≤ r →
    (omegaN n:ℝ) ≤ (misses n r).card + T (1 + (misses n r).card + n.factorization r)

lemma Estimates.euler {T : ℕ → ℝ} (est : Estimates T) {n q : ℕ}
    (H : opn n) (h : special n q) :
    (omegaN n:ℝ) ≤ 1 + T (1 + omegaN (componentIndex n q)) :=
  est.indexSharp H h.1 (fun _ => H.many_powers h)

lemma derive_estimates {T : ℕ → ℝ} (ht : Monotone T)
    (g : ∀ (S X : Finset ℕ) (f : ℕ → ℕ), Covered X S f → (X.card:ℝ) ≤ T S.card) :
    Estimates T := by
  constructor
  · intro n
    exact g _ _ _ (thick_covered n)
  · intro n q H hq
    obtain ⟨p,hp⟩ := H.special_exists
    let X := (n.primeFactors.erase q).erase p
    have pow2 (x) (hx : x ∈ X) : 2 ≤ n.factorization x := by
      obtain ⟨hne,hu⟩ := mem_erase.mp hx
      exact H.many_powers hp (mem_erase.mpr ⟨hne,(mem_erase.mp hu).2⟩)
    have s := remaining_covered hq (show X ⊆ n.primeFactors.erase q from erase_subset ..) pow2
    have z := g _ _ _ s
    change _ ≤ T (omegaN (ArithmeticFunction.sigma 1 (rest n q))) at z
    rw [H.index_count hq] at z
    have ht' : n.primeFactors.card ≤ 2 + X.card := by
      unfold X
      have h1 := card_erase_add_one hq
      by_cases he : p ∈ n.primeFactors.erase q
      · have h2 := card_erase_add_one he; omega
      · rw [erase_eq_of_notMem he]; omega
    unfold omegaN
    exact le_trans (by exact_mod_cast ht' : (n.primeFactors.card:ℝ) ≤ 2 + (X.card:ℝ))
      (add_le_add le_rfl z)
  · intro n q H hq h
    have z := g _ _ _ (remaining_covered hq Subset.rfl h)
    change _ ≤ T (omegaN (ArithmeticFunction.sigma 1 (rest n q))) at z
    rw [H.index_count hq] at z
    rw [omegaN,← card_erase_add_one hq,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add le_rfl z
  · intro n r H hr h3
    have z := (g _ _ _ (H.common_pool hr h3)).trans (ht (H.sink_count hr h3))
    rw [← split_count n r,Nat.cast_add,add_comm]
    exact add_le_add le_rfl z

lemma effective_mono : Monotone effectiveCount := by
  intro i j h
  exact add_le_add le_rfl
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.9) h)

theorem effective_estimates (B : BInput) : Estimates effectiveCount :=
  derive_estimates effective_mono (fun _ _ _ => count_effective B)

theorem subexp_estimates (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ Estimates (fun s => A * b^s) := by
  obtain ⟨A,ha,g⟩ := count_subexp V hb
  exact ⟨A,ha,derive_estimates
    (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le h) ha.le) g⟩

end OPN
