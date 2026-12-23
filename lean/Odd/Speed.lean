import Odd.Contraction

open Finset
noncomputable section
namespace OPN.Chain

variable {G : Finset (Finset ℕ)} {d x y : ℕ} {X : ℕ → ℕ} {κ : ℝ}

lemma Near.stride (h : Near κ x y) : L 8 < 8 * (L x - L y) := by
  have g : 4*y < 3*x := by exact_mod_cast h.separated
  have t : 8*y^8 < x^8 := by
    have u := Nat.pow_le_pow_left g.le 8
    rw [mul_pow,mul_pow] at u
    have p : 0 < y^8 := pow_pos h.dst _
    omega
  have u := (L_lt_iff (mul_pos (by decide) (pow_pos h.dst _)) (pow_pos h.src _)).mpr t
  rw [L_mul (by decide) (pow_pos h.dst _),L_pow,L_pow] at u
  push_cast at u
  linarith only [u]

lemma travel (g : ∀ t < d, Near κ (X t) (X (t+1))) (hp : 0 < d) (hk : 0 ≤ κ) :
    have v := L (X 0) - L (X d)
    (d:ℝ)*L 8 < 8*v ∧ v ≤ d*κ*L (X 0) := by
  have r (t : ℕ) (ht : t < d) : L (X t)-L (X (t+1)) ≤ κ * L (X 0) := by
    have h := g t ht
    have e := L_le h.src (falling (Nat.zero_le t) ht.le g)
    linarith only [h.scale,mul_le_mul_of_nonneg_left e hk]
  dsimp only
  induction d, hp using Nat.le_induction with
  | base =>
    rw [Nat.cast_one,one_mul,one_mul]
    exact ⟨(g 0 (Nat.lt_succ_self _)).stride,r 0 (Nat.lt_succ_self _)⟩
  | @succ d hp ih =>
    have a := ih (fun t ht => g t (Nat.lt.step ht)) (fun t ht => r t (Nat.lt.step ht))
    rw [Nat.cast_succ]
    exact ⟨by linarith only [a.1,(g d (Nat.lt_succ_self _)).stride],by linarith only [a.2,r d (Nat.lt_succ_self _)]⟩

theorem strong_drop (H : Classes G) (hd : G.card ≤ d)
    (g : ∀ t < d, Near κ (X t) (X (t+1)))
    (u : ∀ t < d, mark (jumpLabel X t) ∈ G) (hk : 0 ≤ κ) :
    L (X 0) < ((d:ℝ)+9)*(L (X 0)-L (X d)) ∧ 1 < d*((d:ℝ)+9)*κ := by
  have dp : 0 < d := H.pos.trans_le hd
  have r : 0 < X d := by
    simpa [Nat.sub_add_cancel (show 1 ≤ d by omega)] using (g (d-1) (by omega)).dst
  have v := (g 0 dp).src
  have c := L_le (pow_pos r _) (contract H hd le_rfl g u)
  rw [L_pow,L_pow,L_mul (by decide) v,Nat.cast_succ] at c
  obtain ⟨a,b⟩ := travel g dp hk
  have lower : L (X 0) < ((d:ℝ)+9)*(L (X 0)-L (X d)) := by linarith only [a,c]
  refine ⟨lower,?_⟩
  by_contra! t
  linarith only [lower,mul_le_mul_of_nonneg_left b (show 0 ≤ (d:ℝ)+9 by positivity),
    mul_le_mul_of_nonneg_right t (L_nn v)]

end OPN.Chain
