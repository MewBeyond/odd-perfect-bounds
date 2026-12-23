import Odd.Cardinality
import Mathlib.Data.Nat.Choose.Sum

open Finset
noncomputable section
namespace OPN

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def masks (ι : Type*) [Fintype ι] (r : ℕ) := (univ : Finset ι).powersetCard r

lemma mask_count (i : ι) (r : ℕ) :
    Fintype.card ι * ((masks ι r).filter fun U => i ∈ U).card ≤ (masks ι r).card * r := by
  cases r with
  | zero => simp [masks]
  | succ r =>
    have h0 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have sub : ((masks ι (r+1)).filter fun U => i ∈ U) ⊆
        ((univ.erase i).powersetCard r).image (insert i) := by
      intro U hu
      obtain ⟨hu,hi⟩ := mem_filter.mp hu
      obtain ⟨h1,h2⟩ := mem_powersetCard.mp hu
      exact mem_image.mpr ⟨U.erase i,mem_powersetCard.mpr
        ⟨erase_subset_erase i h1,by rw [card_erase_of_mem hi,h2,Nat.add_sub_cancel]⟩,
        insert_erase hi⟩
    refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)).trans ?_
    rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,masks,card_powersetCard,card_univ]
    have g := Nat.succ_mul_choose_eq (Fintype.card ι-1) r
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel h0] at g
    exact g.le

omit [DecidableEq ι] in
lemma masks_size (r : ℕ) : (masks ι r).card = (Fintype.card ι).choose r := by
  rw [masks,card_powersetCard,card_univ]

lemma mask_mean (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℕ) :
    Fintype.card ι * (∑ U ∈ masks ι r, ∑ i ∈ U, w i) ≤
      ((masks ι r).card:ℝ) * r * ∑ i, w i := by
  have e (U : Finset ι) : ∑ i ∈ U, w i = ∑ i, if i ∈ U then w i else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [e]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,if_pos (mem_univ i)]
  apply mul_le_mul_of_nonneg_right _ (hw i)
  exact_mod_cast mask_count i r

def smallMasks (w : ι → ℝ) (d : ℕ) :=
  (masks ι (Fintype.card ι/d)).filter fun U => (d:ℝ) * ∑ i ∈ U, w i ≤ 1.02 * ∑ i, w i

lemma mask_lower (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hP : 0 < ∑ i, w i) (h : 0 < Fintype.card ι) (d : ℕ) :
    (Fintype.card ι).choose (Fintype.card ι/d) ≤ 51 * (smallMasks w d).card := by
  let r := Fintype.card ι/d
  let A := masks ι r
  let T := ∑ i, w i
  have h0 : 0 < T := hP
  have h1 : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast h
  have bound : (d:ℝ) * (∑ U ∈ A, ∑ i ∈ U, w i) ≤ A.card * T := by
    apply le_of_mul_le_mul_left _ h1
    have e : (r:ℝ) * d ≤ Fintype.card ι := by exact_mod_cast Nat.div_mul_le_self _ _
    linarith only [mul_le_mul_of_nonneg_right (mask_mean w hw r) (Nat.cast_nonneg d (α := ℝ)),
      mul_le_mul_of_nonneg_right e (show 0 ≤ (A.card:ℝ) * T by positivity)]
  have sub : smallMasks w d ⊆ A := filter_subset ..
  have lo : ((A \ smallMasks w d).card:ℝ) * (1.02*T) ≤ (d:ℝ) * ∑ U ∈ A, ∑ i ∈ U, w i := by
    rw [← nsmul_eq_mul,← sum_const,mul_sum A]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun U => (d:ℝ) * ∑ i ∈ U, w i)
      (show A \ smallMasks w d ⊆ A from sdiff_subset)
      (fun U _ _ => mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun i _ => hw i)))
    apply sum_le_sum
    intro U hu
    obtain ⟨g1,g2⟩ := mem_sdiff.mp hu
    exact le_of_not_gt fun e => g2 (mem_filter.mpr ⟨g1,e.le⟩)
  have e := lo.trans bound
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at e
  have final : (A.card:ℝ) ≤ 51 * (smallMasks w d).card := by
    apply le_of_mul_le_mul_right _ h0
    linarith only [e]
  rw [← masks_size]
  exact_mod_cast final

end OPN
