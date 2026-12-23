import Odd.Profile

open Finset
noncomputable section
namespace OPN

/-- An exact labelled example, with the last base composite. -/
def descQ (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 3
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | _ => 22021

def descA (i : Fin 5) : ℕ := if i.val = 4 then 1 else 2

def descTable : Table (Fin 5) where
  q := descQ
  a := descA
  h := 2
  q3 := by decide
  odd := by
    intro i
    rw [Nat.odd_iff]
    revert i
    decide
  a1 := by decide
  h2 := le_rfl
  balance := by
    norm_num [Fin.prod_univ_succ, descQ, descA, geom, sum_range_succ]

lemma desc_value : descTable.value = 198585576189 := by
  norm_num [Table.value,descTable,Fin.prod_univ_succ,descQ,descA]

lemma desc_composite : ¬(descQ 4).Prime := by
  have g : 19 ∣ descQ 4 := by decide
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide) h).mp g
  exact (by decide : 19 ≠ descQ 4) this

lemma desc_cost :
    ∏ i, (4 * descTable.a i / (descTable.a i + (1:ℝ))) = 8192/81 := by
  norm_num [descTable,Fin.prod_univ_succ,descA]

theorem desc_example :
    L 198585576189 + L 2 + 6 ≤ (L 2 + 6) * (8192/81) := by
  have h := descTable.profile
  rw [desc_value,desc_cost] at h
  exact h

end OPN
