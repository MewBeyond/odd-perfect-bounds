import Odd.Return
import Odd.Ratio
import Odd.Separation

/-! An unconditional decrease whenever the quotient classes return. -/

open Finset
noncomputable section
namespace OPN.Chain

variable {G : Finset (Finset ℕ)} {i j n d : ℕ} {X : ℕ → ℕ} {κ : ℝ}

lemma falling (e : i ≤ j) (b : j ≤ n) (g : ∀ t < n, Near κ (X t) (X (t+1))) :
    X j ≤ X i := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | @succ j e ih => exact (g j (by omega)).step.le.trans (ih (by omega))

lemma contract_return {l : ℕ} (H : Classes G) (hd : G.card ≤ d) (e : i < j)
    (g : ∀ t < j, Near κ (X t) (X (t+1)))
    (u : ∀ t < j, mark (jumpLabel X t) ∈ G)
    (hs : segment (jumpLabel X) i j = l^2) : (X j)^(d+1) ≤ (8*X i)^d := by
  have h (t) (ht : t < j) : 0 < jumpLabel X t ∧ mark (jumpLabel X t) ∈ G :=
    ⟨(g t ht).nz,u t ht⟩
  have r : root X i j = (l:ℝ) := by
    rw [root,hs,Nat.cast_pow,Real.sqrt_sq (by positivity)]
  have ep : 0 < l := by
    have b := segment_pos (i := i) (fun t ht => (h t ht).1)
    rw [hs] at b
    exact Nat.pos_of_ne_zero (by intro v; simp [v] at b)
  have y : 2 ≤ X j := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using (g (j-1) (by omega)).base
  have hA := offset_surds H e.le h
  have hi := offset_bound e.le g
  rw [r] at hi
  obtain ⟨_,lo,b⟩ := drift_bound e.le g
  have h0 := lo e
  rw [drift,r] at h0 b
  have a0 : (2:ℝ)*X i ≤ 2*l*X j := by linarith only [hA.nn,h0]
  have a : 2*X i ≤ 2*l*X j := by exact_mod_cast a0
  have v : (↑(2*l*X j-2*X i : ℕ) : ℝ) = 2*l*X j-2*X i := by
    rw [Nat.cast_sub a]
    push_cast
    rfl
  have c := surd_drift H hd hA (by exact_mod_cast ep) (by exact_mod_cast y)
    v (by rw [v]; exact h0) (by rw [v]; exact b) hi
  exact_mod_cast c

theorem contract (H : Classes G) (hd : G.card ≤ d) (hn : d ≤ n)
    (g : ∀ t < n, Near κ (X t) (X (t+1)))
    (u : ∀ t < d, mark (jumpLabel X t) ∈ G) : (X n)^(d+1) ≤ (8*X 0)^d := by
  obtain ⟨i,j,l,e,a,b⟩ := class_repeat (f := jumpLabel X) H hd
    (fun t ht => ⟨(g t (ht.trans_le hn)).nz,u t ht⟩)
  have h := contract_return H hd e (fun t ht => g t (by omega))
    (fun t ht => u t (by omega)) b
  exact (Nat.pow_le_pow_left (falling (a.trans hn) le_rfl g) _).trans
    (h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (falling (Nat.zero_le i)
      (by omega) g)) _))

end OPN.Chain
