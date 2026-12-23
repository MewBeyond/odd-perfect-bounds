import Odd.Frequent

open Finset
noncomputable section
namespace OPN

def inWindow (S R : Finset ℕ) (δ τ : ℝ) (z : ℕ) :=
  sparse (S ∪ R) δ z ∧ τ * weightOf R ≤ L z

lemma peeled (R : Finset ℕ) (τ : ℝ) {δ b A : ℝ} (hb : 1 < b) (ha : 0 ≤ A)
    (dense : ∀ (S X : Finset ℕ), (∀ x ∈ X, inWindow S R δ τ x) →
      (∀ p ∈ S, (1-b⁻¹)*X.card ≤ (clients X p).card) → (X.card:ℝ) ≤ A)
    (S X : Finset ℕ) (hx : ∀ x ∈ X, inWindow S R δ τ x) :
    (X.card:ℝ) ≤ A * b^S.card := by
  induction S using Finset.strongInductionOn generalizing X with
  | _ S ih =>
    by_cases he : ∀ p ∈ S, (1-b⁻¹)*X.card ≤ (clients X p).card
    · exact (dense S X hx he).trans (le_mul_of_one_le_right ha (one_le_pow₀ hb.le))
    push Not at he
    obtain ⟨p,hp,hsmall⟩ := he
    let Y := X.filter (fun z => p ∉ (contact z).primeFactors)
    have hy (z) (hz : z ∈ Y) : inWindow (S.erase p) R δ τ z := by
      obtain ⟨hu,hfree⟩ := mem_filter.mp hz
      obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hx z hu
      refine ⟨⟨h₁,(weight_le ?_).trans h₂⟩,h₃⟩
      intro q hq
      obtain ⟨h0,h1⟩ := mem_sdiff.mp hq
      have hn : q ≠ p := by rintro rfl; contradiction
      exact mem_sdiff.mpr ⟨h0, fun g => h1 (mem_union.mpr ((mem_union.mp g).imp
        (fun e => mem_erase.mpr ⟨hn,e⟩) id))⟩
    have g := ih _ (erase_ssubset hp) Y hy
    have c : ((clients X p).card:ℝ) + Y.card = X.card := by
      exact_mod_cast (filter_card_add_filter_neg_card_eq_card (s := X)
        (fun z => p ∈ (contact z).primeFactors))
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hs : (X.card:ℝ) / b ≤ Y.card := by
      rw [div_eq_inv_mul]
      linarith only [c,hsmall]
    rw [← card_erase_add_one hp,pow_succ,← mul_assoc]
    exact (div_le_iff₀ hb0).mp (hs.trans g)

/-- The constants are uniform in the pool and every individual prime in it. -/
theorem count_window (V : VInput) {δ τ b : ℝ} (hd : 0 < δ) (ht : 0 < τ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ R S X : Finset ℕ, (∀ x ∈ X, inWindow S R δ τ x) →
      (X.card:ℝ) ≤ A * b^S.card := by
  let ρ := 1 - b⁻¹
  have hb0 := zero_lt_one.trans hb
  have hr : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  have hu : ρ ≤ 1 := sub_le_self _ (by positivity)
  let ρ₀ := min (ρ/2) τ
  have lp : 0 < ρ₀ := lt_min (by positivity) ht
  obtain ⟨η,ho,he⟩ := exists_rat_btwn (show 0 < δ/2 by positivity)
  obtain ⟨j,hj⟩ := exists_nat_gt (16/(δ * ρ₀))
  have h0 : 0 < j := by exact_mod_cast (lt_trans (by positivity) hj : (0:ℝ) < j)
  have h1 : 16 ≤ δ * ρ₀ * j := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < δ * ρ₀)).mp hj).le
  obtain ⟨P,hp,C,_,v⟩ := V.bound j h0 η (by exact_mod_cast ho)
  let A := (Real.exp (4*C/δ) + P.totalDegree) / (ρ/2)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,fun R => peeled R τ hb ha.le ?_⟩
  intro S X hX hf
  have h := frequent hr hu (fun z hz => (hX z hz).1.1) hf
  have g := tall_count h1 h0 hd he hp v (S := S ∪ R) (Y := tall S X ρ) (fun x hx => by
    obtain ⟨hz,hh⟩ := mem_filter.mp hx
    obtain ⟨sp,lo⟩ := hX x hz
    refine ⟨sp,?_⟩
    have a := mul_le_mul_of_nonneg_right (min_le_left (ρ/2) τ) (weight_nn S)
    have c := mul_le_mul_of_nonneg_right (min_le_right (ρ/2) τ) (weight_nn R)
    linarith only [hh,lo,a,c,L_nonneg x,mul_le_mul_of_nonneg_left (weight_union S R) lp.le])
  unfold A
  rw [le_div_iff₀ (by positivity),mul_comm (X.card:ℝ)]
  exact h.trans g

theorem count_outside (V : VInput) {δ b : ℝ} (hd : 0 < δ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ S X : Finset ℕ, (∀ x ∈ X, sparse S δ x) →
      (X.card:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,h,g⟩ := count_window V hd (by norm_num : (0:ℝ) < 1) hb
  refine ⟨A,h,fun S X hx => g ∅ S X fun x hu => ?_⟩
  simpa only [inWindow,union_empty,weightOf,sum_empty,mul_zero] using
    And.intro (hx x hu) (L_nonneg x)

end OPN
