import Odd.Gap
import Odd.BInput

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

structure Genuine : Prop where
  prime : ∀ i, Nat.Prime (R.q i)
  inj : Function.Injective R.q

def roots (t : ℕ) := ∏ i, if R.q i < t then R.q i else 1
def shifts (t : ℕ) := ∏ i, if R.q i < t then R.q i - 1 else 1

def S (t : ℕ) := L (R.roots t)
def H (t : ℕ) := L (R.mass t)

lemma roots_pos (t : ℕ) : 0 < R.roots t := by
  apply prod_pos
  intro i _
  split
  · exact R.pos i
  · exact one_pos

lemma shifts_pos (t : ℕ) : 0 < R.shifts t := by
  apply prod_pos
  intro i _
  split
  · exact R.subpos i
  · exact one_pos

lemma shifts_le (t : ℕ) : R.shifts t ≤ R.roots t := by
  refine prod_le_prod' fun i _ => ?_
  split <;> omega

lemma S_nn (t : ℕ) : 0 ≤ R.S t := L_nn (R.roots_pos t)
lemma H_nn (t : ℕ) : 0 ≤ R.H t := L_nn (R.mass_pos t)

lemma dvd_roots {i : ι} {t : ℕ} (h : R.q i < t) : R.q i ∣ R.roots t := by
  have e := dvd_prod_of_mem (fun j => if R.q j < t then R.q j else 1) (mem_univ i)
  simpa only [if_pos h] using e

lemma dvd_shifts {i : ι} {t : ℕ} (h : R.q i < t) : R.q i - 1 ∣ R.shifts t := by
  have e := dvd_prod_of_mem (fun j => if R.q j < t then R.q j - 1 else 1) (mem_univ i)
  simpa only [if_pos h] using e

lemma Lq_le {i : ι} {t : ℕ} (h : R.q i < t) : L (R.q i) ≤ R.S t :=
  L_le_of_dvd (R.pos i) (R.roots_pos t) (R.dvd_roots h)

lemma prime_s_le_close {p : ℕ} (hp : p.Prime) (i : ι) (hd : p ∣ R.s i) : p ≤ R.close i := by
  by_cases ha : R.a i = 1
  · have e : R.s i = R.q i + 1 := by simp [s,geom,ha, sum_range_succ', add_comm]
    rw [close, if_pos ha]
    rw [e] at hd
    have hq := R.q3 i
    have g := Nat.le_of_dvd (Nat.succ_pos _) hd
    have ne : p ≠ R.q i + 1 := by
      obtain h|h := hp.eq_two_or_odd
      · omega
      have := Nat.odd_iff.mp (R.odd i)
      omega
    omega
  · rw [close, if_neg ha]
    exact (Nat.le_of_dvd (R.s_pos i) hd).trans (R.s_lt i).le

variable {R}

lemma Genuine.supply (P : R.Genuine) {p : ℕ} (hp : p.Prime) {i : ι}
    (hd : p ∣ R.s i) : p ∣ R.h ∨ ∃ j, R.q j = p := by
  rcases hp.dvd_mul.mp (dvd_trans hd (R.s_dvd i)) with h|h
  · exact Or.inl h
  obtain ⟨j,_,hj⟩ := (hp.prime.dvd_finset_prod_iff (fun j => R.q j ^ R.a j)).mp h
  exact Or.inr ⟨j, ((Nat.prime_dvd_prime_iff_eq hp (P.prime j)).mp
    (hp.dvd_of_dvd_pow hj)).symm⟩

lemma Genuine.closed (P : R.Genuine) (t : ℕ) {p : ℕ} (hp : p.Prime) {i : ι}
    (hd : p ∣ R.s i) (hi : R.close i < t) : p ∣ R.h * R.roots t := by
  rcases P.supply hp hd with h|⟨j,hj⟩
  · exact dvd_mul_of_dvd_left h _
  have hlt := (R.prime_s_le_close hp i hd).trans_lt hi
  have e := R.dvd_roots (i := j) (hj ▸ hlt : R.q j < t)
  rw [hj] at e
  exact dvd_mul_of_dvd_right e _

lemma Genuine.front (P : R.Genuine) (t : ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ R.A t * R.B t) : p ∣ R.h * R.roots t * R.shifts t := by
  rcases hp.dvd_mul.mp hd with h|h
  · obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finset_prod_iff (R.top t)).mp h
    unfold top at hi
    refine dvd_mul_of_dvd_left ?_ _
    split at hi
    next hc => exact P.closed t hp hi hc
    split at hi
    next hq => exact dvd_mul_of_dvd_right (dvd_trans hi (R.dvd_roots hq)) _
    exact (hp.not_dvd_one hi).elim
  rcases hp.dvd_mul.mp h with hh|hb
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh _) _
  obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finset_prod_iff (R.bot t)).mp hb
  unfold bot at hi
  split at hi
  next hc =>
    have qr := R.dvd_roots ((R.q_le_close i).trans_lt hc)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hp.dvd_of_dvd_pow hi).trans qr) _) _
  split at hi
  next hq => exact dvd_mul_of_dvd_right (dvd_trans hi (R.dvd_shifts hq)) _
  exact (hp.not_dvd_one hi).elim

end OPN.Table
