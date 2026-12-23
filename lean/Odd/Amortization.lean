import Odd.Log

open Finset
noncomputable section
namespace OPN

def buffer (r : ℝ) := max 0 (r - 2.5)
lemma buffer_pos (r : ℝ) : 0 ≤ buffer r := le_max_left _ _
lemma buffer_ge (r : ℝ) : r - 2.5 ≤ buffer r := le_max_right _ _

variable {x r t y m : ℝ}

lemma cost_none (hx : 0 ≤ x) (hx2 : x ≤ 2) (hy : y ≤ 2) (ht : y ≤ t + 0.000001)
    (hb : t * (1+x) ≤ r+x) :
    buffer t - buffer r ≤ -1.2 - 0.038 + 3*(2-x) + 3*(2-y) + 0.000001 := by
  rcases le_total 2.5 t with e|e
  · have q : buffer t = t - 2.5 := max_eq_right (by linarith)
    rw [q]
    linarith only [hy,hx2,hb,buffer_ge r,mul_le_mul_of_nonneg_right e hx]
  · have q : buffer t = 0 := max_eq_left (by linarith)
    rw [q]
    have g := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1+x by linarith)
    linarith only [hb,g,buffer_ge r,hx2,hy,mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy)]

lemma cost_many (hx : 0 ≤ x) (hx2 : x ≤ 2) (hm : 1 ≤ m) (fee : ℝ)
    (hfee : fee * (1+x) ≤ buffer r * x)
    (hfree : fee ≤ buffer r)
    (hb : t * (1+x) ≤ r+x + 1.000001 * m * (1+x)) :
    buffer t - buffer r ≤ (m-1) - fee + (2-x)/2 + 0.000001*m := by
  rcases le_total 2.5 t with e|e
  · have q : buffer t = t - 2.5 := max_eq_right (by linarith)
    rw [q]
    apply (mul_le_mul_iff_left₀ (show 0 < 1+x by linarith)).mp
    linarith only [hb,hfee,buffer_ge r,mul_nonneg (sub_nonneg.mpr hx2) hx]
  · have q : buffer t = 0 := max_eq_left (by linarith)
    rw [q]
    linarith only [hm,hx2,hfree]

lemma amortize (hx : 0 ≤ x) (hx2 : x ≤ 2) (hy : y ≤ 2) (ht : y ≤ t + 0.000001)
    (hb : t * (1+x) ≤ r+x + 1.000001 * m * (1+x))
    (hm : m = 0 ∨ m = 1 ∨ 2 ≤ m) {I : ℝ} (hi : I ≤ 1)
    (he : m = 1 → 1.984 ≤ x → r ≤ 2.56 → I = 0) :
    buffer t - buffer r ≤ 1.2 * (m-1) - 0.038*I + 3*(2-x) + 3*(2-y) + 0.000001*(1+m) := by
  rcases hm with hm|hm
  · subst m
    have g := cost_none hx hx2 hy ht (r := r) (by linarith only [hb])
    linarith only [g,hi]
  have hm1 : 1 ≤ m := by rcases hm with h|h <;> linarith
  have g := cost_many hx hx2 hm1 0 (r := r) (by
    simpa using mul_nonneg (buffer_pos r) hx) (buffer_pos r) hb
  rcases hm with hm|hm
  · rcases le_total x 1.984 with x0|x0
    · linarith only [g,hi,x0,hy,hm]
    rcases le_total r 2.56 with r0|r0
    · linarith only [g,he hm x0 r0,hx2,hy,hm]
    have hz : 0.06 ≤ buffer r := by linarith [buffer_ge r]
    have hfee : 0.038 * (1+x) ≤ buffer r * x := by
      linarith only [x0,mul_le_mul_of_nonneg_right hz hx]
    have u := cost_many hx hx2 hm1 0.038 hfee (by linarith only [hz]) hb
    linarith only [u,hi,hx2,hy,hm]
  · linarith only [g,hi,hx2,hy,hm]

def growthBase : ℝ := 2999/1000

lemma log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b/a ≤ 3 - y + 0.000001*(1+m)) :
    growthBase * (Real.log b - Real.log a - Real.log growthBase) ≤
      0.001 - y + 0.000001*(1+m) := by
  have h0 : 0 < growthBase := by norm_num [growthBase]
  have l := Real.log_le_sub_one_of_pos (div_pos (div_pos hb ha) h0)
  rw [Real.log_div (div_pos hb ha).ne' h0.ne', Real.log_div hb.ne' ha.ne'] at l
  have g := mul_le_mul_of_nonneg_left l h0.le
  rw [mul_sub _ _ 1,mul_div_cancel₀ _ h0.ne',mul_one] at g
  unfold growthBase at *
  linarith only [g,h]

end OPN
