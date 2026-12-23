import Odd.Endpoint

open Finset
noncomputable section
namespace OPN.Chain

def Short (κ : ℝ) (M : ℕ) :=
  ∀ {n : ℕ} (X : ℕ → ℕ), (∀ i < n, Near κ (X i) (X (i+1))) → n ≤ M

lemma Near.relax {x y : ℕ} {κ η : ℝ} (h : Near κ x y) (e : κ ≤ η) : Near η x y :=
  ⟨h.base,h.step,h.divides,(mul_le_mul_of_nonneg_right
    (sub_le_sub_left e _) (L_nn h.src)).trans h.scale⟩

theorem finite_slope (V : VInput) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 0.01 ∧ ∃ M : ℕ, Short κ M := by
  obtain ⟨κ,hk,hu,B,hB⟩ := bounded_labels V
  let d : ℕ := 2^B
  have dp : 0 < d := pow_pos (by decide) _
  have h : (Icc 1 B).powerset.card ≤ d := by
    rw [card_powerset,Nat.card_Icc,Nat.add_sub_cancel]
  refine ⟨min κ (speed d),lt_min hk (speed_pos dp),(min_le_left ..).trans hu,d,?_⟩
  intro n X g
  by_contra! e
  have a (i) (hi : i < d) : jumpLabel X i ≤ B :=
    hB ((g i (by omega)).relax (min_le_left ..))
      ((g (i+1) (by omega)).relax (min_le_left ..))
  obtain ⟨_,_,i,hi,t⟩ := block (classes_support _) h
    (fun t ht => (g t (ht.trans e)).free) (all_marks B a)
  exact t.not_ge ((g i (hi.trans e)).relax (min_le_right ..)).scale

end OPN.Chain
