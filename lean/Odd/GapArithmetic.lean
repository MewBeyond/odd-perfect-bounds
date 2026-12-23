import Odd.Base

open Finset
noncomputable section
namespace OPN

/-- The two equations keep the original integer normalization at both cuts. -/
structure Exchange (p y A B A' B' W : ℕ) : Prop where
  left : A' * W + A * p = A * p * y
  right : B' * W + B * y = B * p * y

variable {p y A B A' B' W : ℕ}

lemma Exchange.increasing (E : Exchange p y A B A' B' W)
    (hB : 0 < B) (hp : 0 < p) (hy : 2*p ≤ y)
    (hs : A' * W < B' * W + p) : A < B := by
  by_contra! h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
  have h0 : 1 ≤ y := by omega
  have e := E.left
  rw [hu] at e
  linarith only [e,E.right,hs,Nat.mul_le_mul_left B hy,
    Nat.mul_le_mul_right p (show 1 ≤ B from hB), Nat.mul_le_mul_left (u*p) h0]

structure Carry (p y A B g d z n : ℕ) : Prop where
  balance : g * p * y + A * p = d + B * y
  total : B + d = n * p
  residue : n + B * z = g * p * (z+1)

lemma Exchange.carry (E : Exchange p y A B A' B' W)
    {g d z : ℕ} (hp : 0 < p) (hy : y = p * (z + 1) + 1)
    (hg : B = A + g) (hd : B' * W = A' * W + d) :
    ∃ n, Carry p y A B g d z n := by
  have eq : g * p * y + A * p = d + B * y := by
    have e := E.right
    rw [hg] at e ⊢
    linarith only [e,E.left,hd]
  have r : g * p * (z+1) * p = (B + d) + B*z*p := by
    rw [hy,hg] at eq
    rw [hg]
    linarith only [eq]
  have hdn : p ∣ B+d := by
    exact (Nat.dvd_add_iff_left (dvd_mul_left p (B*z))).mpr (r ▸ dvd_mul_left _ _)
  obtain ⟨n,hn⟩ := hdn
  rw [mul_comm p] at hn
  refine ⟨n,eq,hn,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [add_mul,← hn]
  exact r.symm

namespace Carry

variable {g d z n : ℕ}

lemma small (c : Carry p y A B g d z n) (hA : 0 < A)
    (hs : 2*d < p) : y ≤ 2*A ∧ n*p ≤ 2*B := by
  have hAp : p ≤ A*p := Nat.le_mul_of_pos_left _ hA
  have h0 : g*p < B := by
    by_contra! h
    linarith only [c.balance, Nat.mul_le_mul_right y h,hAp,hs]
  have h1 : g < n := lt_of_mul_lt_mul_right (by rw [← c.total]; omega) (Nat.zero_le p)
  have h2 := Nat.mul_le_mul_right p (show g + 1 ≤ n from h1)
  rw [← c.total, add_mul, one_mul] at h2
  refine ⟨?_,by have := c.total; omega⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le p) |>.le
  have hy : 0 < y := by
    by_contra! h
    have : y = 0 := by omega
    have := c.balance
    simp only [‹y = 0›,mul_zero,zero_add,add_zero] at this
    omega
  linarith only [c.balance, Nat.mul_le_mul_right y h2, Nat.mul_lt_mul_of_pos_right hs hy,
    Nat.zero_le d]

lemma exact_residue (c : Carry p y A B g d z n) (hn : n < p) (hz : z*d < p) :
    n = z*d ∧ g * (z+1) = n*z ∧ d ∣ B := by
  have e : n + p * (n*z) = z*d + p * (g*(z+1)) := by
    linarith only [c.residue, congrArg (fun x => x*z) c.total]
  have hm := congrArg (fun x => x % p) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hz] at hm
  refine ⟨hm, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
    omega
  · have dv : d ∣ n := ⟨z, by rw [hm,mul_comm]⟩
    exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr
      (c.total.symm ▸ dvd_mul_of_dvd_left dv p : d ∣ B+d)

lemma forces_one (c : Carry p y A B g d z n) (hg : 0 < g)
    (hd : g ∣ B) (eq : g * (z+1) = n*z) : z = 1 := by
  have hn : g ∣ n := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd z)).mpr
    (by rw [c.residue]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨l,hl⟩ := hn
  rw [hl,mul_assoc g l] at eq
  have ht := Nat.eq_of_mul_eq_mul_left hg eq
  have h1 : z ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl z)).mpr ⟨l,by rw [mul_comm z l,← ht]⟩
  exact Nat.eq_one_of_dvd_one h1

end Carry

end OPN
