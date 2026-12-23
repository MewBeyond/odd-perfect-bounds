import Odd.Table

/-! A cut closes exponent-one rows on arrival. No primality or distinctness is used. -/

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def top (t : ℕ) (i : ι) :=
  if R.close i < t then R.s i else if R.q i < t then R.q i else 1

def bot (t : ℕ) (i : ι) :=
  if R.close i < t then R.q i ^ R.a i else if R.q i < t then R.q i - 1 else 1

def cost (t : ℕ) (i : ι) :=
  if R.close i < t then R.q i ^ R.a i else if R.q i < t then R.q i else 1

def A (t : ℕ) := ∏ i, R.top t i
def B (t : ℕ) := R.h * ∏ i, R.bot t i
def mass (t : ℕ) := ∏ i, R.cost t i
def pending (t : ℕ) : Prop := ∃ i, t ≤ R.close i

lemma top_pos (t : ℕ) (i : ι) : 0 < R.top t i := by
  unfold top
  split
  · exact R.s_pos i
  split
  · exact R.pos i
  · exact Nat.one_pos

lemma bot_pos (t : ℕ) (i : ι) : 0 < R.bot t i := by
  unfold bot
  split
  · exact pow_pos (R.pos i) _
  split
  · exact R.subpos i
  · exact Nat.one_pos

lemma bot_le_cost (t : ℕ) (i : ι) : R.bot t i ≤ R.cost t i := by
  unfold bot cost
  split_ifs <;> omega

lemma cost_pos (t : ℕ) (i : ι) : 0 < R.cost t i :=
  (R.bot_pos t i).trans_le (R.bot_le_cost t i)

lemma A_pos (t : ℕ) : 0 < R.A t := prod_pos fun i _ => R.top_pos t i
lemma B_pos (t : ℕ) : 0 < R.B t := mul_pos R.h_pos (prod_pos fun i _ => R.bot_pos t i)
lemma mass_pos (t : ℕ) : 0 < R.mass t := prod_pos fun i _ => R.cost_pos t i
def numer (t : ι → ℕ) := ∏ i, R.top (t i) i
def denom (t : ι → ℕ) := R.h * ∏ i, R.bot (t i) i
def paid (t : ι → ℕ) := ∏ i, R.cost (t i) i
def live (t : ι → ℕ) : Prop := ∃ i, t i ≤ R.close i

lemma paid_pos (t : ι → ℕ) : 0 < R.paid t := prod_pos fun i _ => R.cost_pos (t i) i

lemma denom_le (t : ι → ℕ) : R.denom t ≤ R.h * R.paid t :=
  Nat.mul_le_mul_left _ (prod_le_prod' fun i _ => R.bot_le_cost (t i) i)

lemma numer_lt {t : ι → ℕ} (ht : R.live t) : R.numer t < R.h * R.paid t := by
  obtain ⟨j,hj⟩ := ht
  have single (i : ι) (hi : t i ≤ R.close i) :
      R.top (t i) i * R.q i ^ R.a i < R.s i * R.cost (t i) i := by
    simp only [top, cost, if_neg (not_lt.mpr hi)]
    split
    · rw [mul_comm (R.s i)]
      exact Nat.mul_lt_mul_of_pos_left (R.s_gt i) (R.pos i)
    · simpa only [one_mul, mul_one] using R.s_gt i
  have h : (∏ i, R.top (t i) i * R.q i ^ R.a i) < ∏ i, R.s i * R.cost (t i) i := by
    apply prod_lt_prod (fun i _ => mul_pos (R.top_pos (t i) i) (pow_pos (R.pos i) _))
    · intro i _
      by_cases hc : R.close i < t i
      · simp [top,cost,hc]
      exact (single i (le_of_not_gt hc)).le
    · exact ⟨j, mem_univ _, single j hj⟩
  rw [prod_mul_distrib, prod_mul_distrib, show (∏ i, R.s i) = R.h * R.value from R.balance,
    mul_right_comm] at h
  exact lt_of_mul_lt_mul_right h (Nat.zero_le R.value)

lemma numer_dvd (t : ι → ℕ) : R.numer t ∣ R.h * (R.value * ∏ i, R.q i) := by
  rw [← mul_assoc, show R.h * R.value = ∏ i, R.s i from R.balance.symm, ← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro i _
  unfold top
  split
  · exact dvd_mul_right _ _
  split
  · exact dvd_mul_left _ _
  · exact one_dvd _

lemma difference_ne {t : ι → ℕ} (ht : R.live t) : R.numer t ≠ R.denom t := by
  by_cases ho : ∃ i, R.q i < t i ∧ t i ≤ R.close i
  · obtain ⟨i,hq,hc⟩ := ho
    have dv : 2 ∣ R.bot (t i) i := by
      rw [bot, if_neg (not_lt.mpr hc), if_pos hq]
      obtain ⟨b,hb⟩ := R.odd i
      exact ⟨b, by omega⟩
    have db : 2 ∣ ∏ j, R.bot (t j) j := dvd_trans dv (dvd_prod_of_mem _ (mem_univ i))
    intro he
    have g := R.numer_dvd t
    rw [he, denom, Nat.mul_dvd_mul_iff_left R.h_pos] at g
    have odd := R.value_odd.mul (odd_product (f := R.q) univ (fun j _ => R.odd j))
    have bad := odd.of_dvd_nat (dvd_trans db g)
    exact absurd (Nat.odd_iff.mp bad) (by decide)
  · have hb : R.denom t = R.h * R.paid t := by
      unfold denom paid
      congr 1
      apply prod_congr rfl
      intro i _
      simp only [bot,cost]
      split_ifs with hc hq
      · rfl
      · exact (ho ⟨i,hq,le_of_not_gt hc⟩).elim
      · rfl
    exact (hb ▸ R.numer_lt ht : R.numer t < R.denom t).ne

lemma B_le (t : ℕ) : R.B t ≤ R.h * R.mass t := R.denom_le (fun _ => t)
lemma A_lt {t : ℕ} (ht : R.pending t) : R.A t < R.h * R.mass t := R.numer_lt (t := fun _ => t) ht
lemma gap_ne {t : ℕ} (ht : R.pending t) : R.A t ≠ R.B t := R.difference_ne (t := fun _ => t) ht

end OPN.Table
