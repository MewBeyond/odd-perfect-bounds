import Odd.Receivers

open Finset
noncomputable section
namespace OPN.Meet

def row (n x : ℕ) := geom x (n.factorization x)
def maxPart (n : ℕ) (X : Finset ℕ) := X.fold Nat.lcm 1 (row n)
def overlap (n : ℕ) := (∏ x ∈ n.primeFactors, row n x) / maxPart n n.primeFactors
def suppliers (n p : ℕ) := n.primeFactors.filter fun x => p ∈ (row n x).primeFactors
def shared (n : ℕ) := (overlap n).primeFactors
def freq (n p x : ℕ) := (row n x).factorization p

lemma row_gt (n x : ℕ) : 0 < row n x := geom_pos ..

lemma max_pos (n : ℕ) (S : Finset ℕ) : 0 < maxPart n S := by
  unfold maxPart
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [fold_insert hi]
    exact Nat.lcm_pos (row_gt ..) ih

lemma max_dvd (n a : ℕ) (S : Finset ℕ) :
    maxPart n S ∣ a ↔ ∀ x ∈ S, row n x ∣ a := by
  unfold maxPart
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [fold_insert hi,Nat.lcm_dvd_iff,ih,Finset.forall_mem_insert]

lemma overlap_eq (n : ℕ) :
    maxPart n n.primeFactors * overlap n = ∏ x ∈ n.primeFactors, row n x := by
  apply Nat.mul_div_cancel'
  exact (max_dvd ..).mpr fun x hx => dvd_prod_of_mem _ hx

lemma overlap_pos (n : ℕ) : 0 < overlap n := by
  have e := prod_pos (s := n.primeFactors) fun x _ => row_gt n x
  rw [← overlap_eq] at e
  exact Nat.pos_of_mul_pos_left e

lemma max_val (n p : ℕ) (S : Finset ℕ) : (maxPart n S).factorization p = S.sup (freq n p) := by
  induction S using Finset.induction_on with
  | empty => simp [maxPart]
  | @insert i S hi ih =>
    have h : maxPart n (insert i S) = Nat.lcm (row n i) (maxPart n S) := fold_insert hi
    rw [h,Nat.factorization_lcm (row_gt ..).ne' (max_pos ..).ne',Finsupp.sup_apply,
      ih,sup_insert]
    rfl

lemma column_sum (n p : ℕ) :
    n.primeFactors.sup (freq n p) + (overlap n).factorization p = ∑ x ∈ n.primeFactors, freq n p x := by
  rw [← max_val,← Finsupp.add_apply,← Nat.factorization_mul (max_pos ..).ne' (overlap_pos n).ne',
    overlap_eq,Nat.factorization_prod (fun _ _ => (row_gt ..).ne'),Finsupp.finset_sum_apply]
  rfl

variable {n p x : ℕ}

lemma absent (hx : x ∈ n.primeFactors) (h : x ∉ suppliers n p) : freq n p x = 0 := by
  by_contra e
  exact h (mem_filter.mpr ⟨hx,Finsupp.mem_support_iff.mpr e⟩)

lemma one_owner (hx : x ∈ suppliers n p) (h : (suppliers n p).card ≤ 1) :
    ∑ z ∈ n.primeFactors, freq n p z = freq n p x := by
  rw [sum_eq_single_of_mem x (mem_filter.mp hx).1]
  exact fun z hz hne => absent hz fun g => hne (card_le_one.mp h z g x hx)

lemma single_out (hx : x ∈ suppliers n p) (h : (suppliers n p).card ≤ 1) : p ∉ shared n := by
  intro he
  have e := column_sum n p
  rw [one_owner hx h] at e
  have z := le_sup (f := freq n p) (mem_filter.mp hx).1
  have t := row_pos he
  change 0 < (overlap n).factorization p at t
  omega

end OPN.Meet
