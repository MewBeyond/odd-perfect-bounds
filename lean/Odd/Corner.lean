import Odd.Dominance

open Finset
noncomputable section
namespace OPN.Chain

def cubes (x y : ℕ) (i : Fin 2) := if i = 0 then x^3 else y^3

def cf (P : Plane) (u : DegreePair) : ℝ := ((MvPolynomial.coeff u P:ℚ):ℝ)

def earlierSum (P : Plane) (v : DegreePair) : ℝ :=
  ∑ u ∈ P.support.erase v, |cf P u|

def ratio (P : Plane) (v : DegreePair) : ℝ := earlierSum P v / |cf P v|

lemma ratio_nonneg (P : Plane) (v : DegreePair) : 0 ≤ ratio P v :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

lemma vanish_real {P : Plane} {x y : ℕ}
    (e : MvPolynomial.eval (fun i => (cubes x y i : ℚ)) P = 0) :
    ∑ u ∈ P.support, cf P u * (monomialN x y u:ℝ) = 0 := by
  have g := congrArg (fun t : ℚ => (t:ℝ)) e
  rw [MvPolynomial.eval_eq'] at g
  simpa only [cf,monomialN,Fin.prod_univ_two,cubes,ite_true,ite_false,one_ne_zero,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_zero,Nat.cast_mul,Nat.cast_pow]
    using g

lemma on_corner {P : Plane} {v : DegreePair} (hv : v ∈ P.support)
    (he : ∀ u ∈ P.support.erase v, earlier u v)
    {κ : ℝ} (hk : 3*κ*total v ≤ 1) {x y : ℕ}
    (hy : 0 < y) (h : y ≤ x) (hu : (1-κ)*L x ≤ L y)
    (e : MvPolynomial.eval (fun i => (cubes x y i : ℚ)) P = 0) :
    (x:ℝ) ≤ ratio P v * y := by
  let M := fun u => (monomialN x y u:ℝ)
  have hm (u) : 0 < M u := by unfold M; exact_mod_cast mon_pos (hy.trans_le h) hy u
  have h0 : cf P v ≠ 0 := by unfold cf; exact_mod_cast MvPolynomial.mem_support_iff.mp hv
  have p : 0 < |cf P v| := abs_pos.mpr h0
  have a := sum_erase_add _ (fun u => cf P u * M u) hv
  rw [show ∑ u ∈ P.support, cf P u * M u = 0 from vanish_real e] at a
  dsimp only at a
  have c : |cf P v| * M v ≤ ∑ u ∈ P.support.erase v, |cf P u * M u| := by
    rw [← abs_of_pos (hm v), ← abs_mul,eq_neg_of_add_eq_zero_right a,abs_neg]
    exact abs_sum_le_sum_abs _ _
  have b := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg x)
  rw [mul_sum] at b
  have l : (x:ℝ) * (|cf P v| * M v) ≤ earlierSum P v * ((y:ℝ) * M v) := by
    refine b.trans ?_
    unfold earlierSum
    rw [sum_mul]
    refine sum_le_sum fun u hx => ?_
    rw [abs_mul, abs_of_pos (hm u), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold M
    exact_mod_cast mon_dominance (he u hx) hk hy h hu
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ p]
  apply (mul_le_mul_iff_left₀ (hm v)).mp
  linarith only [l]

end OPN.Chain
