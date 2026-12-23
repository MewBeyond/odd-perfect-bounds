import Odd.Cardinality
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

open Finset
noncomputable section
namespace OPN

def contact (n : ℕ) := n * (n-1)

/-- Integral rational tuples, standard Segre presentations and joint truncation.
The polynomial can contain an arbitrary proper exceptional locus on the chart. -/
structure VInput : Prop where
  bound : ∀ (j : ℕ), 0 < j → ∀ η : ℚ, 0 < η →
    ∃ P : MvPolynomial (Fin j) ℚ, P ≠ 0 ∧ ∃ C : ℕ, 0 < C ∧
    ∀ z : Fin j → ℕ, (∀ i, 2 ≤ z i) → MvPolynomial.eval (fun i => (z i:ℚ)) P ≠ 0 →
      (1-(η:ℝ)) * ∑ i, L (z i) ≤ L (rad (∏ i, contact (z i))) + C

lemma grid_degree {j : ℕ} {P : MvPolynomial (Fin j) ℚ} (hp : P ≠ 0)
    (X : Finset ℕ) (h : ∀ z : Fin j → ℕ, (∀ i, z i ∈ X) →
      MvPolynomial.eval (fun i => (z i:ℚ)) P = 0) : X.card ≤ P.totalDegree := by
  classical
  rcases X.eq_empty_or_nonempty with rfl|hx
  · simp
  let Y := X.image (fun x : ℕ => (x : ℚ))
  have hcard : Y.card = X.card := card_image_of_injective X Nat.cast_injective
  let W := Fintype.piFinset (fun _ : Fin j => Y)
  have e : W.filter (fun f => MvPolynomial.eval f P = 0) = W := by
    apply filter_true_of_mem
    intro f hf
    have hx' : ∀ i, ∃ x : ℕ, x ∈ X ∧ (x:ℚ) = f i := fun i =>
      mem_image.mp (Fintype.mem_piFinset.mp hf i)
    choose z hz hze using hx'
    rw [← funext hze]
    exact h z hz
  have z := MvPolynomial.schwartz_zippel_totalDegree hp Y
  rw [e, Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,hcard, Nat.cast_pow] at z
  have hcard' : (0:NNRat) < X.card := by exact_mod_cast card_pos.mpr hx
  rw [div_self (pow_pos hcard' j).ne',le_div_iff₀ hcard',one_mul] at z
  exact_mod_cast z

end OPN
