import Odd.Rigidity
import Odd.Amortization

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

variable {R}

namespace Genuine

variable (P : R.Genuine)

open scoped Classical

def mark (n : ℕ) : ℝ := if P.regular n then 0 else 1

lemma mark_nn (n : ℕ) : 0 ≤ P.mark n := by unfold mark; split <;> norm_num

lemma mark_bound (n : ℕ) : P.mark n ≤ 1 := by unfold mark; split <;> norm_num

lemma six_charge (B : BInput) {n : ℕ} (h : n+6 ≤ R.size) :
    1 ≤ P.mark n + P.mark (n+1) + P.mark (n+2) + P.mark (n+3) + P.mark (n+4) + P.mark (n+5) := by
  by_contra! g
  have get (j : ℕ) (hj : P.mark j < 1) : P.regular j := by
    by_contra h0
    simp [mark,h0] at hj
  have g0 := P.mark_nn n
  have g1 := P.mark_nn (n+1)
  have g2 := P.mark_nn (n+2)
  have g3 := P.mark_nn (n+3)
  have g4 := P.mark_nn (n+4)
  have g5 := P.mark_nn (n+5)
  apply P.no_six B h <;> apply get <;> linarith

lemma mark_many (B : BInput) (k : ℕ) (hk : k ≤ R.size) :
    (k:ℝ)/6 - 1 ≤ ∑ n ∈ range k, P.mark n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 6
    · have h6 : (k:ℝ) < 6 := by exact_mod_cast h
      exact le_trans (by linarith only [h6]) (sum_nonneg (fun i _ => P.mark_nn i))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    have hl := ih n (by omega) (by omega)
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hl,P.six_charge B hk]

def lossAt (n : ℕ) : ℝ := if n < R.size then P.deficit n else 2

lemma loss_ge (B : BInput) (n : ℕ) : 0 ≤ P.lossAt n := by
  unfold lossAt
  split
  next h => exact P.deficit_nn B h
  · norm_num

lemma cost (B : BInput) {n : ℕ} (hn : n < R.size) :
    buffer (P.height (n+1)) - buffer (P.height n) ≤
      1.2 * (P.count n-1) - 0.038 * P.mark n + 3 * P.lossAt n + 3 * P.lossAt (n+1) +
        0.000001 * (1+P.count n) := by
  have hm : P.count n = 0 ∨ P.count n = 1 ∨ 2 ≤ P.count n := by
    unfold count
    have g : (P.closings n).card = 0 ∨ (P.closings n).card = 1 ∨
        2 ≤ (P.closings n).card := by omega
    exact_mod_cast g
  have hs : P.speed n ≤ 2 := sub_nonneg.mp (P.deficit_nn B hn)
  have he (h1 : P.count n = 1) (h2 : 1.984 ≤ P.speed n) (h3 : P.height n ≤ 2.56) :
      P.mark n = 0 := if_pos (show P.regular n from ⟨h1,h2,h3⟩)
  rw [lossAt, if_pos hn, deficit]
  by_cases h : n+1 < R.size
  · rw [lossAt, if_pos h, deficit]
    exact amortize (P.speed_nn n) hs (sub_nonneg.mp (P.deficit_nn B h)) (P.speed_he h)
      (P.height_step B hn) hm (P.mark_bound n) he
  · rw [lossAt, if_neg h]
    simpa only [sub_zero] using amortize (P.speed_nn n) hs (y := 0) (by norm_num)
      (show 0 ≤ P.height (n+1) + 0.000001 by linarith only [P.height_nn (n+1)])
      (P.height_step B hn) hm (P.mark_bound n) he

end Genuine

end OPN.Table
