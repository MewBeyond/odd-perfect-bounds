import Odd.PrimeCut

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def capital := 10^8 * (10 + budget + L R.h + R.size)
def U (t : ℕ) := R.capital + (1 + eps) * R.S t + eps * R.H t

lemma h_log : L R.h ≤ R.size := by
  have g := L_le R.h_pos R.h_le
  rw [L_pow] at g
  exact g.trans (mul_le_of_le_one_right (by positivity) L_two)

lemma U_bounds (t : ℕ) :
    10^8 * (10 + budget + L R.h + R.size) + (1 + eps) * R.S t ≤ R.U t := by
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num [eps]) (R.H_nn t))

lemma U_reserve (t : ℕ) :
    10^8 * (10 + budget + L R.h + R.size) ≤ R.U t :=
  le_trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num [eps] : 0 ≤ 1 + eps) (R.S_nn t))) (R.U_bounds t)

lemma U_min (t : ℕ) : 1000000000 ≤ R.U t := by
  linarith only [R.U_reserve t, budget_nn, L_nn R.h_pos, Nat.cast_nonneg (α := ℝ) R.size]

lemma U_pos (t : ℕ) : 0 < R.U t := by linarith only [R.U_min t]

lemma S_le_U (t : ℕ) : R.S t ≤ R.U t := by
  have g := R.U_bounds t
  unfold eps at g
  linarith only [g,budget_nn,L_nn R.h_pos,Nat.cast_nonneg (α := ℝ) R.size,R.S_nn t]

lemma gap_log {t : ℕ} (ht : R.pending t) (ht₀ : 0 < t) :
    L (R.gap t) + L t ≤ L (R.peak t) + L R.size := by
  rw [← L_mul (R.gap_pos ht) ht₀, ← L_mul (R.peak_pos _) R.size_pos]
  exact L_le (mul_pos (R.gap_pos ht) ht₀) (R.gap_cap t)

lemma peak_log {t : ℕ} (ht : R.pending t) : L (R.peak t) ≤ L R.h + R.H t := by
  unfold H
  rw [← L_mul R.h_pos (R.mass_pos _)]
  exact L_le (R.peak_pos _) (R.peak_le ht)

lemma open_height {t : ℕ} (ht : R.pending t) (ht₀ : 0 < t) :
    L t ≤ R.H t + 0.000001 * R.U t := by
  linarith only [R.gap_log ht ht₀, R.peak_log ht, L_nn (R.gap_pos ht), R.U_reserve t,
    budget_nn, L_le_self R.size_pos, Nat.cast_nonneg (α := ℝ) R.size, L_nn R.h_pos]

lemma at_q (i : ι) : R.pending (R.q i) := ⟨i,R.q_le_close i⟩

variable {R}

lemma Genuine.peak_abc (P : R.Genuine) (B : BInput) {t : ℕ} (ht : R.pending t) :
    L (R.peak t) ≤ budget + (1+eps) * (L (R.gap t) + L R.h + 2 * R.S t) := by
  have lo : 0 < min (R.A t) (R.B t) := lt_min (R.A_pos t) (R.B_pos t)
  have h : R.gap t + min (R.A t) (R.B t) = R.peak t :=
    Nat.sub_add_cancel ((min_le_left _ _).trans (le_max_left ..))
  have hprod : min (R.A t) (R.B t) * R.peak t = R.A t * R.B t := by
    unfold peak
    rcases le_total (R.A t) (R.B t) with e|e
    · rw [min_eq_left e, max_eq_right e]
    · rw [min_eq_right e, max_eq_left e, mul_comm]
  have hp := mul_pos R.h_pos (R.roots_pos t)
  have z := B.sum (R.gap_pos ht) lo h (mul_pos hp (R.shifts_pos t)) (by
    rw [hprod]; exact fun _ => P.front t)
  rw [L_mul hp (R.shifts_pos t), L_mul R.h_pos (R.roots_pos t)] at z
  have he := L_le (R.shifts_pos t) (R.shifts_le t)
  unfold eps S at *
  linarith only [z,he]

lemma Genuine.open_abc (P : R.Genuine) (B : BInput) {t : ℕ} (ht : R.pending t)
    (ht₀ : 0 < t) : L t ≤ 2 * R.U t := by
  have a := P.peak_abc B ht
  have h := R.gap_log ht ht₀
  have g := R.peak_log ht
  unfold U capital eps at *
  linarith only [a,h,g,R.H_nn t,R.S_nn t,budget_nn,L_nn R.h_pos,L_le_self R.size_pos,
    L_nn ht₀,Nat.cast_nonneg (α := ℝ) R.size]

end OPN.Table
