import Odd.Quadratic
import Odd.Packing
import Odd.Distance

open Finset
noncomputable section
namespace OPN

lemma residue_bits {S X : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hX : ∀ x ∈ X, S ⊆ pool x 2) :
    ∃ f : ℕ → ↥S → Bool, ∀ x ∈ X, ∀ y ∈ X, x < y → ∀ i, f x i = f y i → i.val ∣ y-x := by
  classical
  have localBits (i : ↥S) : ∃ g : ℕ → Bool, ∀ x ∈ X, ∀ y ∈ X, x < y →
      g x = g y → i.val ∣ y-x := by
    let Y := X.image (fun x : ℕ => (x : ZMod i.val))
    have h : Y.card ≤ 2 := by
      apply at_most_roots (hS _ i.property) 2 X
      intro x hx
      apply row_dvd
      change i.val ∈ pool x 2
      exact hX x hx i.property
    have c : Fintype.card ↥Y ≤ Fintype.card Bool := by
      rw [Fintype.card_coe,Fintype.card_bool]
      exact h
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le c
    let a (x : ℕ) (hx : x ∈ X) : ↥Y := ⟨_,mem_image_of_mem _ hx⟩
    refine ⟨fun x => if t : x ∈ X then b (a x t) else false,?_⟩
    intro x hx y hy he eq
    simp only [dif_pos hx,dif_pos hy] at eq
    exact (Nat.modEq_iff_dvd' he.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (congrArg Subtype.val (b.injective eq)))
  choose g hg using localBits
  exact ⟨fun x i => g i x,fun x hx y hy lt i => hg i x hx y hy lt⟩

lemma common_agreement {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (w : ↥S → ℝ) {x y : ℕ} (hxy : x < y)
    (hx : S ⊆ pool x 2) (h1 : ∀ i, w i ≤ massAt (geom x 2) i.val)
    (h2 : ∀ i, w i ≤ massAt (geom y 2) i.val)
    {a b : ↥S → Bool} (hd : ∀ i, a i = b i → i.val ∣ y-x) :
    ∑ i, (if a i = b i then w i else 0) ≤ L y := by
  have hp : 0 < y-x := by omega
  refine le_trans ?_ ((mass_sparse hp hS).trans (L_le hp (Nat.sub_le y _)))
  apply sum_le_sum
  intro i _
  have h := hS _ i.property
  have u := L_nn h.pos
  split
  · rename_i e
    have q : i.val ∣ geom x 2 := row_dvd (hx i.property)
    have v := agree_power hxy h (hd i e) q
    rcases le_total ((geom x 2).factorization i) ((geom y 2).factorization i) with g|g
    · rw [min_eq_left g] at v
      exact (h1 i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) u)
    rw [min_eq_right g] at v
    exact (h2 i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) u)
  exact mul_nonneg (Nat.cast_nonneg _) u

lemma pack_rows {S X : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hr : 0 < height S)
    (hX : ∀ x ∈ X, S ⊆ pool x 2) (w : ↥S → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw' : 0 < ∑ i, w i) (hm : ∀ x ∈ X, ∀ i, w i ≤ massAt (geom x 2) i.val)
    (d : ℕ) (u : ∀ y ∈ X, (d:ℝ) * L y < (d - 2.04:ℝ) * (∑ i, w i)) :
    X.card * S.card.choose (S.card/d) ≤ 51 * 2^S.card := by
  obtain ⟨f,hf⟩ := residue_bits hS hX
  have hc := pool_large_nonempty hr
  rw [← Fintype.card_coe S] at hc ⊢
  apply sphere X f w hw hw' hc d
  intro x hx y hy he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (common_agreement hS w he (hX x hx)
    (hm x hx) (hm y hy) (a := f x) (b := f y) (hf x hx y hy he)) (Nat.cast_nonneg _)) (u y hy)

end OPN
