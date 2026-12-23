import Odd.Rad
import Mathlib.Algebra.BigOperators.Pi

open Finset
noncomputable section
namespace OPN

/-- The length is allowed to vary separately at every base. -/
def Covered (X S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ x ∈ X, Nat.Prime x ∧ 2 ≤ a x ∧ (geom x (a x)).primeFactors ⊆ S

lemma count_cases {α : Type*} (X : Finset α) (p : α → Prop) {c d : ℝ}
    (h1 : ∀ Y ⊆ X, (∀ x ∈ Y, p x) → (Y.card:ℝ) ≤ c)
    (h2 : ∀ Y ⊆ X, (∀ x ∈ Y, ¬ p x) → (Y.card:ℝ) ≤ d) : (X.card:ℝ) ≤ c + d := by
  classical
  have h := add_le_add
    (h1 (X.filter p) (filter_subset ..) fun _ hi => (mem_filter.mp hi).2)
    (h2 (X.filter (fun x => ¬p x)) (filter_subset ..) fun _ hi => (mem_filter.mp hi).2)
  rwa [← Nat.cast_add,filter_card_add_filter_neg_card_eq_card] at h

lemma count_sum {α β : Type*} (X : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ x ∈ X, f x ∈ T) (w : β → ℝ)
    (h : ∀ t ∈ T, ∀ Y ⊆ X, (∀ x ∈ Y, f x = t) → (Y.card:ℝ) ≤ w t) :
    (X.card:ℝ) ≤ ∑ t ∈ T, w t := by
  classical
  have c := sum_fiberwise_of_maps_to hf (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at c
  rw [← c]
  exact sum_le_sum fun t ht => h t ht _ (filter_subset ..) (fun _ hi => (mem_filter.mp hi).2)

lemma count_uniform {α β : Type*} (X : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ x ∈ X, f x ∈ T) (w : ℝ)
    (h : ∀ Y ⊆ X, (∀ x ∈ Y, ∀ y ∈ Y, f x = f y) → (Y.card:ℝ) ≤ w) :
    (X.card:ℝ) ≤ T.card * w := by
  have e := count_sum X T f hf (fun _ => w) (fun _ _ Y hs hy =>
    h Y hs (fun x hx y yy => (hy x hx).trans (hy y yy).symm))
  rwa [sum_const,nsmul_eq_mul] at e

lemma count_small (X : Finset ℕ) (H : ℝ) (pos : ∀ x ∈ X, 0 < x)
    (h : ∀ x ∈ X, L x ≤ H) : (X.card:ℝ) ≤ Real.exp H := by
  have u : X ⊆ Icc 1 ⌊Real.exp H⌋₊ := by
    intro x hx
    refine mem_Icc.mpr ⟨pos _ hx, Nat.le_floor ?_⟩
    rw [← L_exp (pos _ hx)]
    exact Real.exp_le_exp.mpr (h x hx)
  have g := card_le_card u
  rw [Nat.card_Icc,Nat.add_sub_cancel] at g
  exact (Nat.cast_le.mpr g).trans (Nat.floor_le (Real.exp_pos _).le)

lemma count_one (X : Finset ℕ) (h : ∀ x ∈ X, ∀ y ∈ X, x < y → False) : (X.card:ℝ) ≤ 1 := by
  have g : X.card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    rcases lt_trichotomy x y with e|e|e
    · exact (h x hx y hy e).elim
    · exact e
    · exact (h y hy x hx e).elim)
  exact_mod_cast g

lemma pool_sum (S : Finset ℕ) (c : ℝ) :
    ∑ T ∈ S.powerset, c ^ T.card = (1+c) ^ S.card := by
  simpa only [prod_const] using (prod_one_add (f := fun _ => c) S).symm

end OPN
