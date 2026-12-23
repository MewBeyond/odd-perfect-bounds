import Odd.EffectiveCount
import Odd.Leakage

open Finset
noncomputable section
namespace OPN

/-- Cost of the rows surviving the removal of a small set of labels. -/
def Removal (D : ℕ → ℝ) (c E : ℝ) : Prop :=
  ∀ (S X : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ X, Nat.Prime x ∧ 2 ≤ f x) →
    ∃ Z ⊆ X, (Z.card:ℝ) ≤ D S.card ∧
    ∑ x ∈ X \ Z, L (x ^ f x) ≤ E + c * ∑ x ∈ X, off S (geom x (f x))

lemma survive (S X Z : Finset ℕ) (f : ℕ → ℕ) {c E : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ E)
    (g : ∀ x ∈ X \ Z, L (x ^ f x) ≤ c * off S (geom x (f x))) :
    ∑ x ∈ X \ Z, L (x ^ f x) ≤ E + c * ∑ x ∈ X, off S (geom x (f x)) := by
  refine (sum_le_sum g).trans (le_trans ?_ (le_add_of_nonneg_left he))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
    fun _ _ _ => off_nn _ (geom_pos _ _)) hc

theorem effective_removal (B : BInput) : Removal largeCount (10^8) (Real.exp (3*cutoff)) := by
  classical
  intro S X f hX
  let A := X.filter (fun x => cheap S x (f x))
  let Z := A.filter (fun x => cutoff < height (kept S x (f x)))
  have a : A ⊆ X := filter_subset ..
  have z : Z ⊆ A := filter_subset ..
  have ah (x) (hx : x ∈ A) : affordable S x (f x) :=
    ⟨(hX x (a hx)).1,(hX x (a hx)).2,(mem_filter.mp hx).2⟩
  refine ⟨Z,z.trans a,large_count B (f := f) (S := S)
    (fun x hx => ⟨ah x (z hx),(mem_filter.mp hx).2⟩),?_⟩
  have hi := (small_mass B (X := A \ Z) (f := f) (S := S) (by
    intro x hx
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    exact ⟨ah x h,le_of_not_gt fun g => n (mem_filter.mpr ⟨h,g⟩)⟩)).2
  have lo := survive S X A f (c := 10^8) (E := 0) (by norm_num) le_rfl (by
    intro x hx
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    have g : ¬cheap S x (f x) := fun e => n (mem_filter.mpr ⟨h,e⟩)
    unfold cheap at g
    linarith only [g])
  rw [zero_add] at lo
  have sZ := sum_sdiff (f := fun x => L (x^f x)) (z.trans a)
  have sA := sum_sdiff (f := fun x => L (x^f x)) a
  have s := sum_sdiff (f := fun x => L (x^f x)) z
  linarith only [hi,lo,sZ,sA,s]

lemma leak_le_off (S : Finset ℕ) (x a : ℕ) : leakage S x a ≤ off S (geom x a) := by
  rw [leakage,weightOf,off_sum S (geom_pos x a)]
  exact sum_le_sum fun _ h => mass_unit (mem_sdiff.mp h).1

theorem subexp_removal (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ Removal (fun s => A * b^s) 3 0 := by
  obtain ⟨A,ha,g⟩ := count_leaky V (by norm_num : 0 < (1:ℝ)/9) hb
  refine ⟨A,ha,?_⟩
  intro S X f hX
  let Z := X.filter (fun x => 3 * off S (geom x (f x)) ≤ L (x^f x))
  refine ⟨Z,filter_subset ..,g S Z f ?_,survive S X Z f (by norm_num) le_rfl ?_⟩
  · intro x hx
    obtain ⟨h,h1⟩ := mem_filter.mp hx
    obtain ⟨p,a⟩ := hX x h
    refine ⟨p,?_⟩
    rw [L_pow] at h1
    have e : (2:ℝ) ≤ f x := by exact_mod_cast a
    linarith only [h1,leak_le_off S x (f x),mul_le_mul_of_nonneg_right e (L_nn p.pos)]
  intro x hx
  obtain ⟨h,h1⟩ := mem_sdiff.mp hx
  exact le_of_not_gt (fun e => h1 (mem_filter.mpr ⟨h,e.le⟩))

end OPN
