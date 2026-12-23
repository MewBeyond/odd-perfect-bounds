import Odd.Owners
import Odd.LengthLimit

/-! Every ordinary square row has parity support in the shared primes
together with the Euler prime. The quotients may have other prime factors. -/

open Finset
open scoped symmDiff
noncomputable section
namespace OPN.Meet
open Chain

variable {n q x y : ℕ}

lemma row_marks (H : opn n) (s : special n q) (hx : x ∈ n.primeFactors.erase q) :
    mark (row n x) ⊆ insert q (shared n) := by
  intro p hp
  have a := (mem_filter.mp hp).1
  by_cases u : p ∈ shared n
  · exact mem_insert_of_mem u
  have z := ordinary_target H s hx a
  have e : (row n x).factorization p = n.factorization p :=
    full_value H (mem_filter.mpr ⟨(mem_erase.mp hx).2,a⟩) z u
  have t := (mem_filter.mp hp).2
  rw [e] at t
  exact mem_insert.mpr (.inl (H.special_unique ⟨z,t⟩ s))

lemma quotient_marks (H : opn n) (s : special n q) (hx : x ∈ n.primeFactors)
    (a : n.factorization x = 2) (g : Step x y) :
    mark (label x y) ⊆ insert q (shared n) := by
  have z : x ≠ q := by
    rintro rfl
    have m := s.2
    rw [a,Nat.odd_iff] at m
    omega
  have t := row_marks H s (mem_erase.mpr ⟨z,hx⟩)
  rw [row,a,← F_geom,g.one.row,mark_mul g.one.nz (pow_pos g.one.dst _),mark_sq] at t
  intro p hp
  exact t (mem_symmDiff.mpr (.inl ⟨hp,notMem_empty _⟩))

theorem square_run (H : opn n) {d : ℕ} (hd : 2^((shared n).card+1) ≤ d)
    {X : ℕ → ℕ} (hx : ∀ t < d, X t ∈ n.primeFactors ∧ n.factorization (X t) = 2)
    (g : ∀ t < d, Step (X t) (X (t+1))) :
    (X d)^(d+1) ≤ (8*X 0)^d ∧
    L (X 0) < ((d:ℝ)+9)*(L (X 0)-L (X d)) ∧
    ∃ t < d, L (X (t+1)) < (1-speed d)*L (X t) := by
  obtain ⟨e,s⟩ := H.special_exists
  have c : (insert e (shared n)).powerset.card ≤ d := by
    rw [card_powerset]
    exact (Nat.pow_le_pow_right (by decide) (card_insert_le ..)).trans hd
  exact block (classes_support _) c g fun i hi =>
    mem_powerset.mpr (quotient_marks H s (hx i hi).1 (hx i hi).2 (g i hi))

theorem equal_class_example :
    let x : ℕ := 572178747735122201989492
    let u : ℕ := 885554809183085740321
    F x = (93*u^2)*67^2 ∧ F 67 = 93*7^2 ∧ mark (93*u^2) = mark 93 := by
  dsimp only
  refine ⟨by decide,by decide,?_⟩
  rw [mark_mul (by decide) (by decide),mark_sq]
  simp

end OPN.Meet
