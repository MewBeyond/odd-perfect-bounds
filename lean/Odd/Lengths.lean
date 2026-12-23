import Odd.AllValues
import Odd.Gather

open Finset
noncomputable section
namespace OPN

def lengths (n p : ℕ) := (n.factorization p + 1).divisors.filter (fun d => 3 ≤ d)
def lengthCost (n : ℕ) (X : Finset ℕ) := ∑ p ∈ X, (lengths n p).card

lemma lengths_spec {n p d : ℕ} : d ∈ lengths n p ↔ d ∣ n.factorization p+1 ∧ 3 ≤ d := by
  simp [lengths,Nat.mem_divisors]

/-- Charge all selected lengths, with no collapse at a repeated base. -/
lemma assign_lengths {X S : Finset ℕ} {D : ℕ → Finset ℕ}
    (fin : (signatures S).Finite)
    (h : ∀ p ∈ X, ∀ d ∈ D p, p.Prime ∧ 3 ≤ d ∧ (geom p (d-1)).primeFactors ⊆ S) :
    ∑ p ∈ X, (D p).card ≤ (signatures S).ncard := by
  rw [← card_sigma,Set.ncard_eq_toFinset_card _ fin]
  apply card_le_card_of_injOn (fun z => (z.1,z.2-1))
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_sigma.mp hz
    obtain ⟨p,u,e⟩ := h z.1 h1 z.2 h2
    exact fin.mem_toFinset.mpr ⟨p,show 2 ≤ z.2-1 by omega,e⟩
  rintro ⟨x,a⟩ ha ⟨y,b⟩ hb he
  have a1 := (h x (mem_sigma.mp ha).1 a (mem_sigma.mp ha).2).2.1
  have b1 := (h y (mem_sigma.mp hb).1 b (mem_sigma.mp hb).2).2.1
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,he⟩ := he
  have : a = b := by omega
  rw [this]

lemma length_divides {n p d : ℕ} (hp : p ∈ n.primeFactors) (hd : d ∈ lengths n p) :
    geom p (d-1) ∣ geom p (n.factorization p) := by
  obtain ⟨g,k⟩ := lengths_spec.mp hd
  apply geom_sub_length (row_prime hp).two_le
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]

lemma all_lengths (n : ℕ) {c : ℝ}
    (h : (signatures (ArithmeticFunction.sigma 1 n).primeFactors).Finite ∧
      ((signatures (ArithmeticFunction.sigma 1 n).primeFactors).ncard:ℝ) ≤ c) :
    (lengthCost n n.primeFactors:ℝ) ≤ c := by
  refine le_trans (Nat.cast_le.mpr (assign_lengths h.1 ?_)) h.2
  intro p hp d hd
  exact ⟨row_prime hp,(lengths_spec.mp hd).2,Nat.primeFactors_mono
    ((length_divides hp hd).trans (row_geom_dvd hp))
    (ArithmeticFunction.sigma_pos 1 n (Nat.mem_primeFactors.mp hp).2.2).ne'⟩

lemma rest_lengths {n q : ℕ} (hq : q ∈ n.primeFactors) {c : ℝ}
    (h : (signatures (ArithmeticFunction.sigma 1 (rest n q)).primeFactors).Finite ∧
      ((signatures (ArithmeticFunction.sigma 1 (rest n q)).primeFactors).ncard:ℝ) ≤ c) :
    (lengthCost n (n.primeFactors.erase q):ℝ) ≤ c := by
  refine le_trans (Nat.cast_le.mpr (assign_lengths h.1 ?_)) h.2
  intro p hp d hd
  have g := (mem_erase.mp hp).2
  refine ⟨row_prime g,(lengths_spec.mp hd).2,Nat.primeFactors_mono ?_
    (ArithmeticFunction.sigma_pos 1 _ (rest_pos hq).ne').ne'⟩
  rw [← rest_sums hq]
  exact (length_divides g hd).trans (dvd_prod_of_mem _ hp)

theorem effective_lengths (B : BInput) (n : ℕ) :
    (lengthCost n n.primeFactors:ℝ) ≤ effectiveCount (omegaN (ArithmeticFunction.sigma 1 n)) :=
  all_lengths n (effective_signatures B _)

theorem effective_index_lengths (B : BInput) {n q : ℕ} (H : opn n) (hq : q ∈ n.primeFactors) :
    (lengthCost n (n.primeFactors.erase q):ℝ) ≤
      effectiveCount (1+omegaN (componentIndex n q)) := by
  rw [← H.index_count hq]
  exact rest_lengths hq (effective_signatures B _)

theorem subexp_lengths (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧
      (∀ n : ℕ, (lengthCost n n.primeFactors:ℝ) ≤ A * b^(omegaN (ArithmeticFunction.sigma 1 n))) ∧
      (∀ {n q : ℕ}, opn n → q ∈ n.primeFactors →
        (lengthCost n (n.primeFactors.erase q):ℝ) ≤ A * b^(1+omegaN (componentIndex n q))) := by
  obtain ⟨A,ha,g⟩ := subexp_signatures V hb
  refine ⟨A,ha,fun n => all_lengths n (g _),?_⟩
  intro n q H hq
  rw [← H.index_count hq]
  exact rest_lengths hq (g _)

end OPN
