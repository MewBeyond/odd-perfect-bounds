import Odd.SquareSegment

/-! Square classes are encoded by the primes with odd exponent. -/

open Finset
open scoped symmDiff
namespace OPN.Chain

def mark (a : ℕ) := a.primeFactors.filter fun p => Odd (a.factorization p)

lemma mark_iff {a p : ℕ} : p ∈ mark a ↔ Odd (a.factorization p) := by
  rw [mark,mem_filter,← Nat.support_factorization,Finsupp.mem_support_iff]
  exact and_iff_right_of_imp (fun e => by rw [Nat.odd_iff] at e; omega)

lemma mark_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : mark (a*b) = mark a ∆ mark b := by
  ext p
  simp only [mem_symmDiff,mark_iff,Nat.odd_iff,Nat.factorization_mul ha.ne' hb.ne',
    Finsupp.add_apply]
  omega

lemma mark_sq (a : ℕ) : mark (a^2) = ∅ := by
  ext p
  simp only [mark_iff,Nat.odd_iff,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    notMem_empty,iff_false]
  omega

lemma mark_one : mark 1 = ∅ := by simp [mark]

lemma mark_trivial {a : ℕ} (ha : 0 < a) (e : mark a = ∅) : ∃ d : ℕ, a = d^2 := by
  refine ⟨∏ p ∈ a.primeFactors, p^(a.factorization p/2),?_⟩
  rw [← prod_pow]
  refine (row_factor ha.ne').symm.trans (prod_congr rfl ?_)
  intro p _
  have h : p ∉ mark a := by simp [e]
  rw [mark_iff,Nat.odd_iff] at h
  rw [← pow_mul,show a.factorization p / 2 * 2 = a.factorization p by omega]

structure Classes (G : Finset (Finset ℕ)) : Prop where
  unit : ∅ ∈ G
  mul : ∀ {a b : Finset ℕ}, a ∈ G → b ∈ G → a ∆ b ∈ G

variable {G : Finset (Finset ℕ)} {p : ℕ}

lemma classes_support (S : Finset ℕ) : Classes S.powerset := by
  refine ⟨mem_powerset.mpr (empty_subset _),?_⟩
  intro a b ha hb
  apply mem_powerset.mpr
  intro i hi
  rcases mem_symmDiff.mp hi with h|h
  · exact mem_powerset.mp ha h.1
  · exact mem_powerset.mp hb h.1

lemma Classes.pos (h : Classes G) : 0 < G.card := card_pos.mpr ⟨_,h.unit⟩

def omitted (G : Finset (Finset ℕ)) (p : ℕ) := G.filter fun u => p ∉ u

lemma Classes.omit (h : Classes G) (p : ℕ) : Classes (omitted G p) := by
  refine ⟨mem_filter.mpr ⟨h.unit,notMem_empty _⟩,?_⟩
  intro a b ha hb
  obtain ⟨ea,pa⟩ := mem_filter.mp ha
  obtain ⟨eb,pb⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨h.mul ea eb,?_⟩
  simp [mem_symmDiff,pa,pb]

lemma Classes.half (h : Classes G) {a : Finset ℕ} (ha : a ∈ G) (hp : p ∈ a) :
    2 * (omitted G p).card ≤ G.card := by
  have step : (omitted G p).card ≤ (G \ omitted G p).card := by
    refine card_le_card_of_injOn (fun x => x ∆ a) ?_ (symmDiff_left_injective a).injOn
    intro x hx
    obtain ⟨e,k⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨h.mul e ha,?_⟩
    exact fun u => (mem_filter.mp u).2 (mem_symmDiff.mpr (.inr ⟨hp,k⟩))
  have eq := card_sdiff_add_card_eq_card (show omitted G p ⊆ G from filter_subset ..)
  omega

end OPN.Chain
