import Odd.Corner
import Odd.Quadratic
import Odd.Leakage

open Finset
noncomputable section
namespace OPN.Chain

def F (x : ℕ) := x^2+x+1

lemma F_pos (x : ℕ) : 0 < F x := Nat.succ_pos _

lemma F_geom (x : ℕ) : F x = geom x 2 := (quadratic _).symm

lemma F_gap (x : ℕ) (hx : 0 < x) : F x < (x+1)^2 := by
  unfold F
  nlinarith

lemma F_mul {x : ℕ} (hx : 0 < x) : x^3 - 1 = F x * (x-1) := by
  rw [F_geom,show (3:ℕ) = 2+1 from rfl,← geom_mul x 2 hx,Nat.add_sub_cancel]

lemma F_log {x : ℕ} (hx : 2 ≤ x) : L (F x) ≤ 1 + 2 * L x := by
  rw [F_geom]
  have e := L_le (geom_pos x 2) (geom_lt_twice hx 2).le
  rw [L_mul (by decide) (by positivity),L_pow,Nat.cast_ofNat] at e
  linarith only [e,L_two]

structure Near (κ : ℝ) (x y : ℕ) : Prop where
  base : 2 ≤ y
  step : y < x
  divides : y^2 ∣ F x
  scale : (1-κ) * L x ≤ L y

variable {x y z : ℕ} {κ : ℝ}

lemma Near.top (h : Near κ x y) : 2 ≤ x := h.base.trans h.step.le
lemma Near.src (h : Near κ x y) : 0 < x := lt_trans (lt_of_lt_of_le (by decide) h.base) h.step
lemma Near.dst (h : Near κ x y) : 0 < y := lt_of_lt_of_le (by decide) h.base

def label (x y : ℕ) := F x / y^2
lemma Near.row (h : Near κ x y) : F x = label x y * y^2 := (Nat.div_mul_cancel h.divides).symm
lemma Near.nz (h : Near κ x y) : 0 < label x y :=
  Nat.pos_of_mul_pos_right (h.row ▸ F_pos x : 0 < label x y * y^2)

lemma Near.price (h : Near κ x y) : L (label x y) + 2 * L y ≤ 1 + 2 * L x := by
  have e := F_log h.top
  rwa [h.row,L_mul h.nz (pow_pos h.dst _),L_pow,Nat.cast_ofNat] at e

def envelope (x y z : ℕ) := (x*(x-1)*label x y)*(y*(y-1)*label y z)*z

lemma Near.positive (h : Near κ x y) (k : Near κ y z) : 0 < envelope x y z := by
  have x1 := h.top
  have y1 := k.top
  unfold envelope
  exact mul_pos (mul_pos (mul_pos (mul_pos h.src (by omega)) h.nz)
    (mul_pos (mul_pos k.src (by omega)) k.nz)) k.dst

lemma Near.joint (h : Near κ x y) (k : Near κ y z) :
    rad (∏ i : Fin 2, contact (cubes x y i)) ∣ envelope x y z := by
  apply rad_cover (h.positive k)
  intro p hp he
  rw [Fin.prod_univ_two] at he
  simp only [contact,cubes,ite_true,one_ne_zero,ite_false,F_mul h.src,F_mul k.src,
    h.row,k.row] at he
  unfold envelope
  simp only [hp.dvd_mul,pow_succ,pow_zero,hp.not_dvd_one] at he ⊢
  tauto

lemma Near.joint_log (h : Near κ x y) (k : Near κ y z) :
    L (rad (∏ i : Fin 2, contact (cubes x y i))) ≤ 6*L x - L z + 2 := by
  apply (L_le_of_dvd (rad_pos _) (h.positive k) (h.joint k)).trans
  have a := h.top
  have b := h.base
  have x1 : 0 < x-1 := by omega
  have y1 : 0 < y-1 := by omega
  have r := mul_pos h.src x1
  have s := mul_pos k.src y1
  have rr := mul_pos r h.nz
  have ss := mul_pos s k.nz
  rw [envelope,L_mul (mul_pos rr ss) k.dst,L_mul rr ss,L_mul r h.nz,L_mul s k.nz,
    L_mul h.src x1,L_mul k.src y1]
  linarith only [h.price,k.price,L_le x1 (Nat.sub_le _ _),L_le y1 (Nat.sub_le _ _),
    L_le h.dst h.step.le]

end OPN.Chain
