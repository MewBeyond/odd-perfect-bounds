import Odd.Drop

/-! A size bound for a bounded initial segment. Later quotients can be arbitrary. -/

open Finset
noncomputable section
namespace OPN.Chain

variable {d n B : ℕ} {X : ℕ → ℕ}

lemma head_control (g : ∀ t < d, Step (X t) (X (t+1))) (a : ∀ t < d, jumpLabel X t ≤ B) :
    (X 0)^2 ≤ B^d * (X d)^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := (g d (Nat.lt_succ_self _)).one
    have b : (X d)^2 ≤ B * (X (d+1))^2 := by
      refine le_trans (show (X d)^2 ≤ F (X d) by unfold F; omega) ?_
      rw [h.row]
      exact Nat.mul_le_mul_right _ (a d (Nat.lt_succ_self _))
    rw [pow_succ B d,mul_assoc]
    exact (ih (fun i hi => g i (by omega)) (fun i hi => a i (by omega))).trans
      (Nat.mul_le_mul_left _ b)

theorem endpoint (hd : d = 2^B) (g : ∀ t < d, Step (X t) (X (t+1)))
    (a : ∀ t < d, jumpLabel X t ≤ B) : (X d)^2 ≤ (64*B^d)^d := by
  have r : (Icc 1 B).powerset.card ≤ d := by
    rw [card_powerset,Nat.card_Icc,Nat.add_sub_cancel,hd]
  have p : 0 < d := by rw [hd]; positivity
  have px : 0 < X d := by
    simpa [Nat.sub_add_cancel p] using (g (d-1) (by omega)).one.dst
  have c := (block (classes_support _) r g (all_marks _ a)).1
  have f := head_control g a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((X d)^2)^d by positivity)
  calc
    _ = ((X d)^(d+1))^2 := by rw [pow_succ (X d) d,mul_pow,pow_right_comm (X d) 2 d]
    _ ≤ ((8*X 0)^d)^2 := Nat.pow_le_pow_left c _
    _ = (64*(X 0)^2)^d := by rw [pow_right_comm,mul_pow]; rfl
    _ ≤ (64*(B^d*(X d)^2))^d := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ f) _
    _ = _ := by rw [← mul_assoc,mul_pow (64*B^d),mul_comm]

lemma decreasing {j : ℕ} (h : j ≤ n) (g : ∀ t < n, Step (X t) (X (t+1))) :
    n ≤ j + X j := by
  have a : n + X n ≤ j + X j := by
    induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | @succ n h ih =>
      have e := ih fun i hi => g i (by omega)
      have := (g n (by omega)).step
      omega
  omega

theorem bounded_prefix (hd : d = 2^B) (hn : d ≤ n)
    (g : ∀ t < n, Step (X t) (X (t+1))) (a : ∀ t < d, jumpLabel X t ≤ B) :
    (n-d)^2 ≤ (X d)^2 ∧ (X d)^2 ≤ (64*B^d)^d := by
  have := decreasing hn g
  exact ⟨Nat.pow_le_pow_left (by omega) _,endpoint hd (fun t ht => g t (ht.trans_le hn)) a⟩

end OPN.Chain
