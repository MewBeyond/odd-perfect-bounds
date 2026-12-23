import Odd.Alphabet
import Odd.SquareSegment

open Finset
noncomputable section
namespace OPN.Chain

def jumpLabel (X : ℕ → ℕ) (i : ℕ) := label (X i) (X (i+1))

def offset (f : ℕ → ℕ) (i j : ℕ) := ∑ t ∈ Ico i j, Real.sqrt (segment f i t)

def root (X : ℕ → ℕ) (i j : ℕ) := Real.sqrt (segment (jumpLabel X) i j)

def drift (X : ℕ → ℕ) (i j : ℕ) :=
  2 * root X i j * X j - 2 * X i - offset (jumpLabel X) i j

def error (x y : ℕ) := 2 * Real.sqrt (label x y) * y - 2 * x - 1

lemma Near.error_bound {κ : ℝ} {x y : ℕ} (h : Near κ x y) :
    0 < error x y ∧ error x y * y ≤ 1 := by
  let t := 2 * Real.sqrt (label x y) * y
  have e : t^2 = 4*((x:ℝ)^2+x+1) := by
    have r := h.row
    unfold t
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    unfold F at r
    have r' : (x:ℝ)^2+x+1 = label x y * (y:ℝ)^2 := by exact_mod_cast r
    rw [r']
    ring
  have ht : 0 ≤ t := by unfold t; positivity
  have t0 : 2*(x:ℝ)+1 < t := by
    by_contra! h0
    nlinarith only [e,mul_self_le_mul_self ht h0]
  have err : error x y = t-2*x-1 := rfl
  have ep : 0 < error x y := by linarith only [err,t0]
  refine ⟨ep,?_⟩
  have upper : 3*(y:ℝ) ≤ t+2*x+1 := by
    have yx := Nat.cast_le (α := ℝ) |>.mpr h.step.le
    linarith only [t0,yx,Nat.cast_nonneg (α := ℝ) x]
  rw [err] at ep ⊢
  nlinarith only [e,mul_le_mul_of_nonneg_left upper ep.le]

lemma drift_start (X : ℕ → ℕ) (i : ℕ) : drift X i i = 0 := by
  simp [drift,root,offset,segment]

lemma offset_succ (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    offset f i (j+1) = offset f i j + Real.sqrt (segment f i j) :=
  sum_Ico_succ_top h _

lemma drift_step (X : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    drift X i (j+1) = drift X i j + root X i j * error (X j) (X (j+1)) := by
  unfold drift
  rw [offset_succ _ h]
  unfold root segment
  rw [prod_Ico_succ_top h,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  unfold error jumpLabel
  ring

lemma drift_bound {κ : ℝ} {i j : ℕ} {X : ℕ → ℕ} (h : i ≤ j)
    (g : ∀ t < j, Near κ (X t) (X (t+1))) :
    0 ≤ drift X i j ∧ (i < j → 0 < drift X i j) ∧
      drift X i j * X j ≤ offset (jumpLabel X) i j := by
  induction j, h using Nat.le_induction with
  | base => simp [drift_start,offset]
  | @succ j h ih =>
    obtain ⟨a,_,b⟩ := ih fun t ht => g t (by omega)
    have s := g j (by omega)
    obtain ⟨p,v⟩ := s.error_bound
    have r : 0 < root X i j := Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (segment_pos fun t ht => (g t (by omega)).nz))
    rw [drift_step _ h,offset_succ _ h]
    have z := add_pos_of_nonneg_of_pos a (mul_pos r p)
    refine ⟨z.le,fun _ => z,?_⟩
    change _ ≤ _ + root X i j
    linarith only [b,mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr s.step.le) a,
      mul_le_mul_of_nonneg_left v r.le]

end OPN.Chain
