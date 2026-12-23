import Odd.Exits

open Finset
noncomputable section
namespace OPN.Meet

variable {θ : ℝ} {D : Rate θ} {n q x y : ℕ} {S : Finset ℕ}
variable (H : opn n) (hq : special n q)

lemma anchor {δ : ℝ} (hx : x ∈ active δ n q S) : x ∈ n.primeFactors :=
  (mem_erase.mp (ordinary hx)).2

include H hq

lemma forced (hx : x ∈ active D.loss n q S) : n.factorization x = 2 := by
  by_contra he
  have a : 4 ≤ n.factorization x := by
    obtain ⟨r,e⟩ := H.even_others hq (ordinary hx)
    have := H.many_powers hq (ordinary hx)
    omega
  have g : (4:ℝ) ≤ n.factorization x := by exact_mod_cast a
  have c := (child_lower H hq S x).trans (child_upper H (anchor hx) q S)
  have t := open_row H hq hx
  have j := log_lower H (anchor hx)
  have u := mul_le_mul_of_nonneg_right g (L_nonneg x)
  have l := mul_le_mul_of_nonneg_right D.loss_small (mass_nn n x)
  have r := mul_le_mul_of_nonneg_right D.loss_small (L_nonneg x)
  unfold massAt at l t c
  linarith only [t,c,u,l,r,j]

lemma delivery (hx : x ∈ active D.loss n q S) :
    D.ρ * massAt n x ≤ ∑ y ∈ direct n q S x, massAt n y := by
  have t := open_row H hq hx
  have e := forced H hq hx
  rw [massAt,e,Nat.cast_ofNat] at t ⊢
  have l := mul_nonneg D.loss_pos.le (L_nonneg x)
  unfold Rate.loss at t l
  linarith only [t,l,child_lower H hq S x]

lemma falling (hx : x ∈ active D.loss n q S) (hy : y ∈ direct n q S x) :
    y < x ∧ y^2 ∣ Chain.F x ∧ massAt n y ≤ massAt n x :=
  descent H hq (anchor hx) (forced H hq hx) hy

lemma consecutive (hx : x ∈ active D.loss n q S) (hy : y ∈ direct n q S x)
    (hc : (1-D.κ)*massAt n x ≤ massAt n y) (he : y ∈ active D.loss n q S) :
    Chain.Near D.κ x y := by
  have e := falling H hq hx hy
  refine ⟨(row_prime (direct_row hy)).two_le,e.1,e.2.1,?_⟩
  rw [massAt,massAt,forced H hq hx,forced H hq he,Nat.cast_ofNat] at hc
  linarith only [hc]

lemma send (hx : x ∈ active D.loss n q S) :
    D.factor (active D.loss n q S) x * (massAt n x)^θ ≤
      D.ρ * ∑ y ∈ direct n q S x, D.factor (active D.loss n q S) y * (massAt n y)^θ := by
  refine D.propagate (massAt n) _ _ hx (zero_lt_one.trans_le (base_mass H (anchor hx)))
    (delivery H hq hx) fun _ hy => ⟨zero_lt_one.trans_le (base_mass H (direct_row hy)),
      (falling H hq hx hy).2.2,consecutive H hq hx hy⟩

end OPN.Meet
