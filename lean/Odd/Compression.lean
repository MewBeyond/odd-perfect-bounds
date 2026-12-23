import Odd.Tree
import Odd.Deletion

open Finset
noncomputable section
namespace OPN.Meet

lemma squash {θ : ℝ} (hi : θ < 1) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (Z : Finset ℕ) :
    ((∑ x ∈ Z, w x) + 7)^θ ≤ (∑ x ∈ Z, (w x)^θ) + 7 := by
  let T := (∑ x ∈ Z, w x) + 7
  have u : 1 ≤ T := by
    unfold T
    linarith only [sum_nonneg (s := Z) (f := w) (fun i _ => hw i)]
  have t := zero_lt_one.trans_le u
  have z : (∑ x ∈ Z, w x) ≤ (∑ x ∈ Z, (w x)^θ) * T^(1-θ) := by
    rw [sum_mul]
    refine sum_le_sum fun i h => ?_
    have l := Real.rpow_le_rpow (hw i) ((single_le_sum (fun j _ => hw j) h).trans
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 7))) (sub_pos.mpr hi).le
    rcases (hw i).eq_or_lt with e|e
    · exact e.symm.le.trans (mul_nonneg (Real.rpow_nonneg (hw i) _) (Real.rpow_nonneg t.le _))
    have j := mul_le_mul_of_nonneg_left l (Real.rpow_nonneg (hw i) θ)
    rw [← Real.rpow_add e,add_sub_cancel,Real.rpow_one] at j
    exact j
  change T^θ ≤ _
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos t (1-θ))).mp
  rw [← Real.rpow_add t,add_sub_cancel,Real.rpow_one,add_mul]
  exact add_le_add z (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow u (sub_pos.mpr hi).le))

lemma compress {n : ℕ} (H : opn n) (Z : Finset ℕ) {θ : ℝ} (ht : 0 < θ) (hi : θ < 1) :
    (L n)^θ ≤ ((∑ x ∈ n.primeFactors \ Z, (massAt n x)^θ)+7) * (4:ℝ)^Z.card := by
  have e := Table.deletion_four H.1 H.2 Z
  simp_rw [L_pow] at e
  have m : 0 ≤ (∑ x ∈ n.primeFactors \ Z, massAt n x) + 7 :=
    add_nonneg (sum_nonneg (fun _ _ => mass_nn ..)) (by norm_num)
  change L n ≤ ((∑ x ∈ n.primeFactors \ Z, massAt n x) + 7)*(4:ℝ)^Z.card at e
  have h := Real.rpow_le_rpow (L_nonneg _) e ht.le
  rw [Real.mul_rpow m (by positivity)] at h
  exact h.trans (mul_le_mul (squash hi (massAt n) (mass_nn n) _)
    (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) hi.le) (by positivity)
    (add_nonneg (sum_nonneg (fun _ _ => Real.rpow_nonneg (mass_nn ..) _)) (by norm_num)))

lemma compress_cost {n q : ℕ} (H : opn n) (hq : special n q) {θ : ℝ} (D : Rate θ)
    (S : Finset ℕ) :
    (L n)^θ ≤ (7+Forest.toll D.ρ D.minimum * (2/D.loss) * multiplicityCost n S) *
      (4:ℝ)^(protectedSet H hq D S).card := by
  have c : ∑ x ∈ paid D.loss n S, (massAt n x)^θ ≤ 2 / D.loss * multiplicityCost n S := by
    refine (sum_le_sum fun _ hx => Real.rpow_le_self_of_one_le
      (base_mass H (paid_subset _ _ _ hx)) D.hi.le).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ D.loss_pos,mul_comm]
    exact paid_mass n S
  have e := (protected_rest H hq D S).trans (mul_le_mul_of_nonneg_left c
    (Forest.toll_pos D.lt D.min_pos).le)
  exact (compress H _ D.lo D.hi).trans
    (mul_le_mul_of_nonneg_right (by linarith only [e]) (by positivity))

end OPN.Meet
