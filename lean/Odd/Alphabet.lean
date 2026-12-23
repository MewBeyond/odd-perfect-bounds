import Odd.Adjacent

open Finset
noncomputable section
namespace OPN.Chain

variable {x y z : ℕ} {κ : ℝ}

lemma Near.bounded_away (h : Near κ x y) (k : Near κ y z)
    (hk : κ ≤ 0.01) {C : ℕ}
    (hu : (1-((1/24:ℚ):ℝ)) * ∑ i : Fin 2, L (cubes x y i) ≤
      L (rad (∏ i : Fin 2, contact (cubes x y i))) + C) :
    L x ≤ 2*((C:ℝ)+2) := by
  have g := hu.trans (add_le_add (h.joint_log k) le_rfl)
  norm_num only [Fin.sum_univ_two,cubes,ite_true,one_ne_zero,ite_false,L_pow,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_ofNat] at g
  linarith only [g,h.scale,k.scale,mul_le_mul_of_nonneg_right hk (L_nonneg x),
    mul_le_mul_of_nonneg_right hk (L_nonneg y),L_nonneg x]

lemma Near.cap (h : Near κ x y) {M : ℝ} (g : (x:ℝ) ≤ M * y) :
    label x y ≤ ⌈2*M^2⌉₊ := by
  have hc := (show F x = geom x 2 by rw [F_geom]).trans_lt (geom_lt_twice h.top 2)
  rw [h.row] at hc
  have e : (label x y:ℝ) * (y:ℝ)^2 < 2*(x:ℝ)^2 := by exact_mod_cast hc
  have t := pow_le_pow_left₀ (Nat.cast_nonneg x) g 2
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil (2*M^2))
  have hy : (0:ℝ) < y := by exact_mod_cast h.dst
  apply (mul_le_mul_iff_left₀ (pow_pos hy 2)).mp
  linarith only [e,t]

/-- A single bivariate contact inequality suffices even at its exceptional points. -/
theorem bounded_labels (V : VInput) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 0.01 ∧ ∃ B : ℕ, ∀ {x y z : ℕ},
      Near κ x y → Near κ y z → label x y ≤ B := by
  obtain ⟨P,hp,C,_,g⟩ := V.bound 2 (by decide) (1/24) (by norm_num)
  obtain ⟨v,hv,he⟩ := top_corner hp
  let κ := (1:ℝ)/(100+3*total v)
  have hk : κ ≤ 0.01 := by
    unfold κ
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) (total v)]
  have hκ : 3 * κ * total v ≤ 1 := by
    unfold κ
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  let M := max (ratio P v) (Real.exp (2*((C:ℝ)+2)))
  refine ⟨κ,by unfold κ; positivity,hk,⌈2*M^2⌉₊,?_⟩
  intro x y z h k
  apply h.cap
  by_cases ee : MvPolynomial.eval (fun i => (cubes x y i : ℚ)) P = 0
  · exact (on_corner hv he hκ h.dst h.step.le h.scale ee).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  have hc : ∀ i : Fin 2, 2 ≤ cubes x y i := by
    intro i
    unfold cubes
    split
    · exact power_ge h.top 2
    · exact power_ge h.base 2
  have hl := Real.exp_le_exp.mpr (h.bounded_away k hk (g _ hc ee))
  rw [L_exp h.src] at hl
  have hy : (1:ℝ) ≤ y := by exact_mod_cast h.dst
  exact (le_trans hl (le_max_right ..)).trans
    (le_mul_of_one_le_right ((Real.exp_pos _).le.trans (le_max_right ..)) hy)

end OPN.Chain
