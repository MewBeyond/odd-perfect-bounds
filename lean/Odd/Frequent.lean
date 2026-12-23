import Odd.Contacts

open Finset
noncomputable section
namespace OPN

def tall (S X : Finset ℕ) (ρ : ℝ) :=
  X.filter (fun z => ρ * weightOf S / 4 ≤ L z)

lemma frequent {S X : Finset ℕ} {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hx : ∀ z ∈ X, 2 ≤ z)
    (hf : ∀ p ∈ S, ρ * X.card ≤ (clients X p).card) :
    ρ/2 * X.card ≤ (tall S X ρ).card := by
  have w := weight_nn S
  rcases w.eq_or_lt with hw|hw
  · have all : tall S X ρ = X := by
      refine filter_true_of_mem fun z _ => ?_
      rw [← hw, mul_zero,zero_div]
      exact L_nonneg z
    rw [all]
    exact mul_le_of_le_one_left (by positivity) (by linarith only [hu])
  have lower : ρ * X.card * weightOf S ≤ ∑ z ∈ X, touch S z := by
    rw [tally,weightOf,mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hf p hp) (L_nonneg _)
  have upper (z) (hz : z ∈ X) :
      touch S z ≤ (if ρ * weightOf S / 4 ≤ L z then weightOf S else 0) +
        ρ/2 * weightOf S := by
    split
    · exact (touch_le _ _).trans (le_add_of_nonneg_right (by positivity))
    next h => linarith only [touch_height S (hx _ hz),h]
  have h := lower.trans (sum_le_sum upper)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  apply (mul_le_mul_iff_left₀ hw).mp
  unfold tall
  linarith only [h]

def sparse (S : Finset ℕ) (δ : ℝ) (z : ℕ) : Prop :=
  2 ≤ z ∧ outside S z ≤ (1-δ) * L z

lemma joint_bound {S : Finset ℕ} {j : ℕ} {δ : ℝ} {z : Fin j → ℕ}
    (h : ∀ i, sparse S δ (z i)) :
    L (rad (∏ i, contact (z i))) ≤ weightOf S + (1-δ) * ∑ i, L (z i) := by
  rw [mul_sum]
  exact (union_count _ _ (fun i => (h i).1)).trans
    (add_le_add le_rfl (sum_le_sum fun i _ => (h i).2))

lemma tall_budget {S : Finset ℕ} {j : ℕ} {ρ δ : ℝ}
    (hj : 16 ≤ δ * ρ * j) (hd : 0 < δ)
    (z : Fin j → ℕ) (h : ∀ i, ρ * weightOf S / 4 ≤ L (z i)) :
    weightOf S ≤ δ / 4 * ∑ i, L (z i) := by
  have g := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  linarith only [mul_le_mul_of_nonneg_right hj (weight_nn S),mul_le_mul_of_nonneg_left g hd.le]

lemma tall_count {S Y : Finset ℕ} {j : ℕ} {ρ δ : ℝ} {η : ℚ} {C : ℕ}
    {P : MvPolynomial (Fin j) ℚ} (hj : 16 ≤ δ * ρ * j)
    (hj0 : 0 < j) (hd : 0 < δ) (he : (η:ℝ) < δ/2) (hp : P ≠ 0)
    (v : ∀ z : Fin j → ℕ, (∀ i, 2 ≤ z i) → MvPolynomial.eval (fun i => (z i:ℚ)) P ≠ 0 →
      (1-(η:ℝ)) * ∑ i, L (z i) ≤ L (rad (∏ i, contact (z i))) + C)
    (hy : ∀ x ∈ Y, sparse S δ x ∧ ρ * weightOf S / 4 ≤ L x) :
    (Y.card:ℝ) ≤ Real.exp (4*C/δ) + P.totalDegree := by
  apply count_cases Y (fun x => L x ≤ 4*C/δ)
  · intro X hs ht
    exact count_small X _ (fun x hx => lt_of_lt_of_le (by decide : 0 < 2) (hy x (hs hx)).1.1) ht
  intro X hs ht
  apply Nat.cast_le.mpr
  apply grid_degree hp
  intro z hz
  by_contra hn
  have h (i) := hy _ (hs (hz i))
  have u := v z (fun i => (h i).1.1) hn
  have a := joint_bound (z := z) (fun i => (h i).1)
  have b := tall_budget hj hd z (S := S) (fun i => (h i).2)
  have f : 4*C/δ < ∑ i, L (z i) := by
    let i : Fin j := ⟨0,hj0⟩
    exact (lt_of_not_ge (ht _ (hz i))).trans_le
      (single_le_sum (fun i _ => L_nonneg (z i)) (mem_univ i))
  have e := mul_le_mul_of_nonneg_right he.le (sum_nonneg (s := univ) (fun i _ => L_nonneg (z i)))
  linarith only [u,a,b,e,(div_lt_iff₀ hd).mp f]

end OPN
