import Odd.BaseHeights
import Odd.Residues

open Finset
noncomputable section
namespace OPN

def surplus (x : ℕ) := geom x 2 / rad (geom x 2)

lemma surplus_spec (x : ℕ) : geom x 2 = rad (geom x 2) * surplus x :=
  (Nat.mul_div_cancel' (rad_dvd _)).symm

lemma surplus_dvd (x : ℕ) : surplus x ∣ geom x 2 :=
  dvd_of_mul_left_dvd (surplus_spec x).symm.dvd

lemma surplus_pos (x : ℕ) : 0 < surplus x :=
  Nat.pos_of_dvd_of_pos (surplus_dvd x) (geom_pos x 2)

lemma quadratic (x : ℕ) : geom x 2 = x^2 + x + 1 := by
  simp only [geom,sum_range_succ,pow_zero,pow_one,range_zero,sum_empty]
  ring

lemma no_nine (x : ℕ) (h : 3 ∣ 2*x+1) : ¬ 9 ∣ geom x 2 := by
  have r : x = 3*(x/3)+1 := by omega
  have e : geom x 2 = 9*((x/3)^2+x/3) + 3 := by
    rw [quadratic]
    conv_lhs => rw [r]
    ring
  rw [e]
  omega

lemma no_branch {x p : ℕ} (hp : Nat.Prime p) (h : p ∣ surplus x) : ¬p ∣ 2*x+1 := by
  intro hd
  have hg := h.trans (surplus_dvd x)
  have hr := dvd_rad_of_dvd hp (geom_pos x 2) hg
  have eq : 4 * geom x 2 = (2*x+1)^2 + 3 := by rw [quadratic]; ring
  have h3 := dvd_mul_of_dvd_right hg 4
  rw [eq] at h3
  have e : p ∣ 3 := (Nat.dvd_add_iff_right (dvd_pow hd (by decide : 2 ≠ 0))).mpr h3
  have pe := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp e
  subst p
  apply no_nine x hd
  exact (mul_dvd_mul hr h).trans (surplus_spec x).symm.dvd

lemma rad_one {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    (rad n).factorization p = 1 := by
  have h : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
  let S := n.primeFactors.erase p
  have hS : ∀ q ∈ S, Nat.Prime q := fun _ hq => row_prime (mem_erase.mp hq).2
  have pe : ¬p ∣ primorial S := by
    intro g
    have he := Nat.mem_primeFactors.mpr ⟨hp,g,(primorial_pos hS).ne'⟩
    change p ∈ (∏ q ∈ S, q).primeFactors at he
    rw [Nat.primeFactors_prod hS] at he
    exact (mem_erase.mp he).1 rfl
  have eq : rad n = p * primorial S := (mul_prod_erase _ (fun q => q) h).symm
  rw [eq,Nat.factorization_mul hp.ne_zero (primorial_pos hS).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd pe,hp.factorization_self,add_zero]

lemma agree_power {x y p : ℕ} (hxy : x < y) (hp : Nat.Prime p)
    (hd : p ∣ y-x) (hs : p ∣ geom x 2) :
    min ((geom x 2).factorization p) ((geom y 2).factorization p) ≤
      (y-x).factorization p := by
  have hy : y-x ≠ 0 := by omega
  have h0 : 1 ≤ (y-x).factorization p := hp.factorization_pos_of_dvd hy hd
  by_cases g : p ∣ surplus x
  · have nc : ¬ p ∣ x+y+1 := by
      intro a
      apply no_branch hp g
      apply (Nat.dvd_add_iff_left hd).mpr
      rwa [show 2*x+1+(y-x) = x+y+1 by omega]
    have diff : geom y 2 = geom x 2 + (y-x) * (x+y+1) := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hxy.le
      rw [Nat.add_sub_cancel_left,quadratic,quadratic]
      ring
    let t := (geom x 2).gcd (geom y 2)
    have tx : t ∣ geom x 2 := Nat.gcd_dvd_left _ _
    have ty : t ∣ geom y 2 := Nat.gcd_dvd_right _ _
    rw [diff] at ty
    have v := (Nat.dvd_add_iff_right tx).mpr ty
    have ht : t ≠ 0 := (Nat.gcd_pos_of_pos_left _ (geom_pos x 2)).ne'
    have hp0 : x+y+1 ≠ 0 := by omega
    have z := (Nat.factorization_le_iff_dvd ht (mul_ne_zero hy hp0)).mpr v p
    rw [Nat.factorization_mul hy hp0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nc,add_zero] at z
    unfold t at z
    rwa [Nat.factorization_gcd (geom_pos _ _).ne' (geom_pos _ _).ne',
      Finsupp.inf_apply] at z
  apply (min_le_left _ _).trans
  have he := congrArg (fun n => Nat.factorization n p) (surplus_spec x)
  simp only [Nat.factorization_mul (rad_pos _).ne' (surplus_pos _).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd g,add_zero] at he
  rw [he]
  rwa [rad_one (geom_pos x 2) hp hs]

end OPN
