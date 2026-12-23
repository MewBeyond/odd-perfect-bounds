import Odd.VInput

open Finset
noncomputable section
namespace OPN.Chain

abbrev DegreePair := Fin 2 →₀ ℕ
abbrev Plane := MvPolynomial (Fin 2) ℚ
def total (v : DegreePair) := v 0 + v 1

def earlier (u v : DegreePair) :=
  total u < total v ∨ total u = total v ∧ u 0 < v 0

lemma top_corner {P : Plane} (hp : P ≠ 0) :
    ∃ v ∈ P.support, ∀ u ∈ P.support.erase v, earlier u v := by
  obtain ⟨z,hz,h⟩ := exists_max_image _ total (MvPolynomial.support_nonempty.mpr hp)
  let S := P.support.filter fun i => total i = total z
  have he : S.Nonempty := ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨v,hv,hi⟩ := exists_max_image _ (fun w => w 0) he
  obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
  refine ⟨v,hv1,?_⟩
  intro u hu
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  rcases (h u hu).lt_or_eq with hu0|hu0
  · exact Or.inl (hu0.trans_eq hv2.symm)
  have ht := hu0.trans hv2.symm
  refine Or.inr ⟨ht,lt_of_le_of_ne (hi u (mem_filter.mpr ⟨hu,hu0⟩)) ?_⟩
  intro h0
  unfold total at ht
  exact hne (Finsupp.ext (Fin.forall_fin_two.mpr ⟨h0,by omega⟩))

def monomialN (x y : ℕ) (v : DegreePair) := (x^3)^(v 0) * (y^3)^(v 1)

lemma mon_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (v : DegreePair) :
    0 < monomialN x y v := by unfold monomialN; positivity

lemma mon_log {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (v : DegreePair) :
    L (monomialN x y v) = v 0 * (3 * L x) + v 1 * (3 * L y) := by
  rw [monomialN,L_mul (by positivity) (by positivity)]
  simp only [L_pow,Nat.cast_ofNat]

lemma mon_dominance {u v : DegreePair} {κ : ℝ} {x y : ℕ} (hu : earlier u v)
    (hk : 3*κ*total v ≤ 1) (hy : 0 < y) (h : y ≤ x) (he : (1-κ)*L x ≤ L y) :
    x * monomialN x y u ≤ y * monomialN x y v := by
  have hx := hy.trans_le h
  have x0 := L_nn hx
  have y0 := L_nn hy
  have b := sub_nonneg.mpr (L_le hy h)
  apply le_of_not_gt
  intro lt
  have f := (L_lt_iff (mul_pos hy (mon_pos hx hy v)) (mul_pos hx (mon_pos hx hy u))).mpr lt
  rw [L_mul hy (mon_pos hx hy v),L_mul hx (mon_pos hx hy u),mon_log hx hy,mon_log hx hy] at f
  rcases hu with hu|⟨hu,hv⟩
  · have a : (total u:ℝ) + 1 ≤ total v := by exact_mod_cast hu
    unfold total at a hk
    push_cast at a hk
    linarith only [f,x0,y0,mul_le_mul_of_nonneg_right hk x0,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (v 1)),
      mul_le_mul_of_nonneg_right a x0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (u 1)) b,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (v 0)) (show 0 ≤ κ * L x by linarith only [he,b])]
  · have a : (total u:ℝ) = total v := by exact_mod_cast hu
    have c : (u 0:ℝ)+1 ≤ v 0 := by exact_mod_cast hv
    unfold total at a
    push_cast at a
    linarith only [b,f,mul_le_mul_of_nonneg_right c b,congrArg (fun t => t*L y) a]

end OPN.Chain
