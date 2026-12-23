import Odd.SphereRate
import Odd.Agreements

open Finset
noncomputable section
namespace OPN

/-- Common prime powers enhance the separation of the binary residue vectors. -/
lemma quadratic_count (B : BInput) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hr : cutoff < L (primorial S)) (X : Finset ℕ)
    (h : ∀ x ∈ X, 2 ≤ x ∧ Rich x 2 S) :
    (X.card:ℝ) ≤ (10^6 + 10^12) * (1.899:ℝ)^S.card := by
  have hp : 0 < height S := cutoff_pos.trans hr
  rw [add_mul]
  apply count_cases X (fun x => L x ≤ 0.95001 * height S)
  · intro Y sub lo
    apply easy_rate
    apply pack_rows hS hp (fun x hx => (h x (sub hx)).2.sub)
      (fun p => L p) (fun i => L_nn (hS _ i.property).pos) ((height_sum hS).symm ▸ hp)
    · intro x hx i
      apply mass_unit
      change i.val ∈ pool x 2
      exact (h x (sub hx)).2.sub i.property
    intro y hy
    rw [height_sum hS]
    push_cast
    linarith only [hp,lo y hy]
  intro Y sub lo
  have high (x) (hx : x ∈ Y) :
      S ⊆ (geom x 2).primeFactors ∧
      1.9 * height S ≤ ∑ p : ↥S, massAt (geom x 2) p := by
    have hx' := (h x (sub hx)).2
    have le := hx'.mass
    rw [L_pow] at le
    push_cast at le
    exact ⟨hx'.sub,by linarith only [le,lo x hx,hp]⟩
  obtain ⟨Z,sz,w,hw,hw',hm,hz⟩ := common_mass hS hp (fun x => geom x 2) high
  refine hz.trans (hard_rate ?_)
  have hZ : 0 < ∑ i, w i := by rw [hw']; positivity
  refine pack_rows hS hp (fun x hx => (h x (sub (sz hx))).2.sub) w hw hZ hm 25 ?_
  intro y hy
  obtain ⟨p,e⟩ := h y (sub (sz hy))
  have u : L y ≤ 1.00001 * height S := level_two B p e hr
  rw [hw']
  push_cast
  linarith only [u,hp]

end OPN
