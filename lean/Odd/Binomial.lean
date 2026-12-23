import Odd.Cardinality
import Mathlib.Data.Nat.Choose.Sum

open Finset
noncomputable section
namespace OPN

def binEntry (h d i : ℕ) := h.choose i * (d-1)^(h-i)

lemma bin_ratio {h d i : ℕ} (hi : i < h) :
    binEntry h d (i+1) * ((i+1)*(d-1)) = binEntry h d i * (h-i) := by
  unfold binEntry
  conv_rhs => rw [show (d-1)^(h-i) = (d-1)^(h-(i+1))*(d-1) by rw [← pow_succ]; congr 1; omega]
  have t := Nat.choose_succ_right_eq h i
  linear_combination (norm := ring) ((d-1)^(h-(i+1)) * (d-1)) * t

lemma bin_max {d h j : ℕ} (hd : 2 ≤ d) (hj : j ≤ h) :
    binEntry h d j ≤ binEntry h d (h/d) := by
  let r := h/d
  have rd : r*d ≤ h := Nat.div_mul_le_self _ _
  have hr : h < (r+1)*d := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (Nat.lt_succ_self _)
  have rh : r ≤ h := Nat.div_le_self _ _
  rcases le_total j r with hjr|hrj
  · have t (i : ℕ) (hi : i < r) : binEntry h d i ≤ binEntry h d (i+1) := by
      apply le_of_mul_le_mul_right _ (show 0 < (i+1)*(d-1) from Nat.mul_pos (Nat.succ_pos i) (by omega))
      rw [bin_ratio (hi.trans_le rh)]
      apply Nat.mul_le_mul_left
      have a := (Nat.mul_le_mul_right d (show i+1 ≤ r from hi)).trans rd
      rw [Nat.mul_sub_left_distrib,mul_one]
      omega
    have g (m : ℕ) (hm : j ≤ m) (hm' : m ≤ r) : binEntry h d j ≤ binEntry h d m := by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih => exact (ih (by omega)).trans (t m hm')
    exact g r hjr le_rfl
  · have t (i : ℕ) (hi : r ≤ i) (h1 : i < h) : binEntry h d (i+1) ≤ binEntry h d i := by
      apply le_of_mul_le_mul_right _ (show 0 < (i+1)*(d-1) from Nat.mul_pos (Nat.succ_pos i) (by omega))
      rw [bin_ratio h1]
      apply Nat.mul_le_mul_left
      have a : h < (i+1)*d := hr.trans_le (Nat.mul_le_mul_right d (Nat.succ_le_succ hi))
      rw [Nat.mul_sub_left_distrib,mul_one]
      omega
    have g (m : ℕ) (hm : r ≤ m) (hm' : m ≤ h) : binEntry h d m ≤ binEntry h d r := by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m he ih => exact (t m he hm').trans (ih (by omega))
    exact g j hrj hj

lemma bin_top {d : ℕ} (hd : 2 ≤ d) (h : ℕ) :
    d^h ≤ (h+1) * binEntry h d (h/d) := by
  have e := add_pow (1:ℕ) (d-1) h
  rw [Nat.add_sub_of_le (by omega : 1 ≤ d)] at e
  rw [e]
  have t := sum_le_sum (s := range (h+1)) fun j hj =>
    bin_max hd (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [one_pow,one_mul,Nat.cast_id,mul_comm _ (Nat.choose h _),sum_const,
    card_range,smul_eq_mul,binEntry] using t

lemma bin_lower {d : ℕ} {b : ℝ} (hd : 2 ≤ d) (hb : 0 < b)
    (test : b^d * ((d-1:ℕ):ℝ)^(d-1) ≤ (d:ℝ)^d) (h : ℕ) :
    b^h ≤ (d-1:ℕ) * ((h:ℝ)+1) * h.choose (h/d) := by
  let c := ((d-1:ℕ):ℝ)
  have hc : 1 ≤ c := by unfold c; exact_mod_cast (show 1 ≤ d-1 by omega)
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hd0 : 0 < d := by omega
  have ht : h < (h/d+1)*d := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self _)
  have ht' : (h-h/d)*d ≤ (d-1)*h+d := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,mul_comm d h]
    rw [add_mul,one_mul] at ht
    omega
  have first : b^h * c^(h-h/d) ≤ (d:ℝ)^h * c := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd0.ne').mp
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm h d,pow_mul,mul_pow,← pow_mul (d:ℝ),mul_comm h d]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc ht') (by positivity)).trans ?_
    rw [pow_add,pow_mul,← mul_assoc,← mul_pow]
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) test h) (by positivity)
  have upper : (d:ℝ)^h ≤ ((h:ℝ)+1) * (h.choose (h/d) * c^(h-h/d)) := by
    unfold c
    exact_mod_cast bin_top hd h
  apply le_of_mul_le_mul_right _ (pow_pos hc0 (h-h/d))
  exact first.trans ((mul_le_mul_of_nonneg_right upper hc0.le).trans_eq (by unfold c; ring))

lemma bin25 (h : ℕ) :
    (1.1828:ℝ)^h ≤ 24 * ((h:ℝ)+1) * h.choose (h/25) := by
  exact bin_lower (by decide : 2 ≤ 25) (by norm_num) (by norm_num) h

lemma bin45 (h : ℕ) :
    (1.11:ℝ)^h ≤ 44 * ((h:ℝ)+1) * h.choose (h/45) := by
  exact bin_lower (by decide : 2 ≤ 45) (by norm_num) (by norm_num) h

end OPN
