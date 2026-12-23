import Odd.Masks
import Odd.Binomial

open Finset
noncomputable section
namespace OPN

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def flipMask (f : ι → Bool) (U : Finset ι) : ι → Bool :=
  fun i => (f i) ^^ decide (i ∈ U)

omit [Fintype ι] in
lemma flip_unique {f : ι → Bool} {U V : Finset ι} (e : flipMask f U = flipMask f V) :
    U = V := by
  ext i
  simpa [flipMask] using congrFun e i

lemma necessary_loss (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {d : ℕ}
    {f g : ι → Bool} {U V : Finset ι}
    (hu : U ∈ smallMasks w d) (hv : V ∈ smallMasks w d)
    (e : flipMask f U = flipMask g V) :
    ((d:ℝ)-2.04) * (∑ i, w i) ≤ (d:ℝ) * ∑ i, if f i = g i then w i else 0 := by
  have z (i : ι) :
      w i ≤ (if f i = g i then w i else 0) + (if i ∈ U then w i else 0) +
        (if i ∈ V then w i else 0) := by
    have g0 := hw i
    by_cases a : i ∈ U
    · simp only [if_pos a]; split_ifs <;> linarith
    by_cases b : i ∈ V
    · simp only [if_pos b]; split_ifs <;> linarith
    have t : f i = g i := by simpa [flipMask,a,b] using congrFun e i
    simp [a,b,t]
  have h := sum_le_sum (s := univ) fun i _ => z i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at h
  simp only [filter_mem_eq_inter,univ_inter] at h
  rw [← sum_filter]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d (α := ℝ)),
    (mem_filter.mp hu).2,(mem_filter.mp hv).2]

lemma sphere (X : Finset ℕ) (f : ℕ → ι → Bool)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hP : 0 < ∑ i, w i)
    (h : 0 < Fintype.card ι) (d : ℕ)
    (dist : ∀ x ∈ X, ∀ y ∈ X, x < y →
      (d:ℝ) * ∑ i, (if f x i = f y i then w i else 0) < (d-2.04:ℝ) * (∑ i, w i)) :
    X.card * (Fintype.card ι).choose (Fintype.card ι/d) ≤ 51 * 2 ^ Fintype.card ι := by
  let G := fun a : ℕ × Finset ι => flipMask (f a.1) a.2
  let A := smallMasks w d
  have inj : Set.InjOn G ↑(X ×ˢ A) := by
    rintro ⟨x,U⟩ h1 ⟨y,V⟩ h2 e
    obtain ⟨hx,hu⟩ := mem_product.mp h1
    obtain ⟨hy,hv⟩ := mem_product.mp h2
    change flipMask (f x) U = flipMask (f y) V at e
    rcases lt_trichotomy x y with t|t|t
    · exact ((dist x hx y hy t).not_ge (necessary_loss w hw hu hv e)).elim
    · subst y; rw [flip_unique e]
    exact ((dist y hy x hx t).not_ge (necessary_loss w hw hv hu e.symm)).elim
  have g := card_le_univ ((X ×ˢ A).image G)
  rw [card_image_of_injOn inj, card_product,Fintype.card_fun,Fintype.card_bool] at g
  refine (Nat.mul_le_mul_left X.card (mask_lower w hw hP h d)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ g

end OPN
