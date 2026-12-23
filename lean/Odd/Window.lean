import Odd.AllValues

open Finset
noncomputable section
namespace OPN

theorem all_windows (V : VInput) {δ τ b : ℝ} (hd : 0 < δ) (ht : 0 < τ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ S R : Finset ℕ, {z | inWindow S R δ τ z}.Finite ∧
      ({z | inWindow S R δ τ z}.ncard:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,ha,g⟩ := count_window V hd ht hb
  exact ⟨A,ha,fun S R => every_subset _ (fun Y hy => g R S Y fun _ hz => hy hz)⟩

theorem window_rows (V : VInput) {τ b : ℝ} (ht : 0 < τ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S R X : Finset ℕ) (f : ℕ → ℕ), Covered X (S ∪ R) f →
      (∀ x ∈ X, τ * weightOf R ≤ L (x^f x)) → (X.card:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,ha,g⟩ := count_window V (by norm_num : (0:ℝ) < 1/3) ht hb
  refine ⟨A,ha,?_⟩
  intro S R X f h hl
  let u (x) := x^(f x+1)
  have inj : Set.InjOn u X := fun x hx y hy e =>
    prime_eq_of_pow (h x hx).1 (h y hy).1 (Nat.succ_pos _) e
  rw [← card_image_of_injOn inj]
  refine g R S _ ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hp,hm,hs⟩ := h x hx
  exact ⟨sparse_full hp.two_le hm hs,(hl x hx).trans (L_le (pow_pos hp.pos _)
    (Nat.pow_le_pow_right hp.pos (Nat.le_succ _)))⟩

end OPN
