import Odd.Pruning

open Finset
noncomputable section
namespace OPN

def leakage (S : Finset ℕ) (x a : ℕ) :=
  weightOf ((geom x a).primeFactors \ S)

lemma weight_support {n : ℕ} (hn : 0 < n) : weightOf n.primeFactors ≤ L n := by
  rw [weightOf,← L_rad]
  exact L_le_of_dvd (rad_pos _) hn (rad_dvd _)

lemma power_leak (S : Finset ℕ) {x : ℕ} (hx : 2 ≤ x) (a : ℕ) :
    outside S (x^(a+1)) ≤ 2 * L x + leakage S x a := by
  have hx' : 0 < x := by omega
  have ht : 0 < x-1 := by omega
  have hprod : x^(a+1) - 1 = geom x a * (x-1) := by
    rw [← geom_mul x a hx',Nat.add_sub_cancel]
  have sb : (contact (x^(a+1))).primeFactors \ S ⊆
      (x.primeFactors ∪ (x-1).primeFactors) ∪ ((geom x a).primeFactors \ S) := by
    rw [contact,hprod,Nat.primeFactors_mul (pow_pos hx' _).ne'
      (mul_pos (geom_pos x a) ht).ne', Nat.primeFactors_mul (geom_pos x a).ne' ht.ne',
      Nat.primeFactors_pow _ (Nat.succ_ne_zero _)]
    intro p hp
    simp only [mem_sdiff,mem_union] at hp ⊢
    tauto
  apply (weight_le sb).trans
  refine (weight_union _ _).trans (add_le_add ?_ le_rfl)
  rw [two_mul]
  exact (weight_union _ _).trans (add_le_add (weight_support hx')
    ((weight_support ht).trans (L_le ht (Nat.sub_le _ _))))

lemma power_ge {x : ℕ} (hx : 2 ≤ x) (a : ℕ) : 2 ≤ x^(a+1) :=
  hx.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

lemma sparse_power {S : Finset ℕ} {x a : ℕ} {δ : ℝ} (hx : 2 ≤ x)
    (h : leakage S x a ≤ ((1-δ) * ((a:ℝ)+1) - 2) * L x) : sparse S δ (x^(a+1)) := by
  refine ⟨power_ge hx a, (power_leak S hx a).trans ?_⟩
  rw [L_pow,Nat.cast_add,Nat.cast_one]
  linarith only [h]

lemma sparse_full {S : Finset ℕ} {x a : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a)
    (hf : (geom x a).primeFactors ⊆ S) : sparse S (1/3) (x^(a+1)) := by
  apply sparse_power hx
  rw [leakage,sdiff_eq_empty_iff_subset.mpr hf,weightOf,sum_empty]
  refine mul_nonneg ?_ (L_nonneg _)
  linarith [show (2:ℝ) ≤ a by exact_mod_cast ha]

theorem count_leaky (V : VInput) {δ b : ℝ} (hd : 0 < δ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S X : Finset ℕ) (a : ℕ → ℕ),
      (∀ x ∈ X, x.Prime ∧ leakage S x (a x) ≤ ((1-δ) * ((a x:ℝ)+1) - 2) * L x) →
      (X.card:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,ha,hA⟩ := count_outside V hd hb
  refine ⟨A,ha,?_⟩
  intro S X a h
  let f := fun x => x^(a x+1)
  have hf : Set.InjOn f X := fun x hx y hy he =>
    prime_eq_of_pow (h x hx).1 (h y hy).1 (Nat.succ_pos _) he
  rw [← card_image_of_injOn hf]
  apply hA
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact sparse_power (h x hx).1.two_le (h x hx).2

theorem count_subexp (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S X : Finset ℕ) (a : ℕ → ℕ), Covered X S a →
      (X.card:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,ha,hA⟩ := count_outside V (by norm_num : 0 < (1:ℝ)/3) hb
  refine ⟨A,ha,?_⟩
  intro S X a h
  let f := fun x => x^(a x+1)
  have hf : Set.InjOn f X := fun x hx y hy he =>
    prime_eq_of_pow (h x hx).1 (h y hy).1 (Nat.succ_pos _) he
  rw [← card_image_of_injOn hf]
  apply hA
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact sparse_full (h x hx).1.two_le (h x hx).2.1 (h x hx).2.2

end OPN
