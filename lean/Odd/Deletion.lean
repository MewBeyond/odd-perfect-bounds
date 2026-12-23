import Odd.Profile

open Finset
noncomputable section
namespace OPN.Table

variable {ι : Type*} [Fintype ι] (R : Table ι)

def prepay [DecidableEq ι] (D : Finset ι) (i : ι) :=
  if i ∈ D then 0 else R.close i + 1

lemma prepay_cost [DecidableEq ι] (D : Finset ι) :
    L (R.paid (R.prepay D)) = ∑ i, if i ∈ D then 0 else L (R.q i ^ R.a i) := by
  rw [paid,L_prod _ (fun i _ => R.cost_pos _ i)]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ D
  · simp [prepay,cost,h,L_one]
  simp [prepay,cost,h]

lemma prepay_factor [DecidableEq ι] (D : Finset ι) :
    ∏ e ∈ R.waiting (R.prepay D), (1 + R.weight e) =
      ∏ i, (if i ∈ D then 4 * R.a i / (R.a i + (1:ℝ)) else 1) := by
  unfold waiting
  rw [prod_filter,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  by_cases h : i ∈ D
  · by_cases ha : R.a i = 1
    · norm_num [weight,extra,prepay,h,ha]
    simp [weight,extra,prepay,h,ha]
    field_simp
    ring
  have hq := R.q_le_close i
  have hn : ¬ R.close i + 1 ≤ R.q i := by omega
  simp [label,prepay,h,hn]

/-- Rows outside D may be entered at full cost before the first event. -/
theorem deletion [DecidableEq ι] (D : Finset ι) :
    L R.value + L R.h + 6 ≤
      ((∑ i, if i ∈ D then 0 else L (R.q i ^ R.a i)) + L R.h + 6) *
        ∏ i, (if i ∈ D then 4 * R.a i / (R.a i + (1:ℝ)) else 1) := by
  have h := R.profile_at (R.prepay D)
  rwa [reserve,prepay_cost,prepay_factor] at h

theorem deletion_number {n h : ℕ} (hn : Odd n) (hh : 2 ≤ h)
    (eq : ArithmeticFunction.sigma 1 n = h * n) (D : Finset ℕ) :
    L n + L h + 6 ≤
      ((∑ p ∈ n.primeFactors \ D, L (p ^ n.factorization p)) + L h + 6) *
        ∏ p ∈ n.primeFactors ∩ D, (4 * n.factorization p / (n.factorization p + (1:ℝ))) := by
  let X := (univ : Finset ↥n.primeFactors).filter (fun i => i.val ∈ D)
  have z := (ofNumber hn hh eq).deletion X
  rw [ofNumber_value] at z
  have e1 : n.primeFactors \ D = n.primeFactors.filter fun p => p ∉ D := by ext; simp
  have e2 : n.primeFactors ∩ D = n.primeFactors.filter fun p => p ∈ D := by ext; simp
  rw [e1,e2,sum_filter,prod_filter]
  rw [sum_subtype n.primeFactors (fun _ => Iff.rfl)
    (fun p : ℕ => if p ∉ D then L (p ^ n.factorization p) else 0)]
  rw [prod_subtype n.primeFactors (fun _ => Iff.rfl)
    (fun p : ℕ => if p ∈ D then 4 * n.factorization p / (n.factorization p + (1:ℝ)) else 1)]
  simpa only [X,mem_filter,mem_univ,true_and,ite_not] using z

theorem deletion_four {n : ℕ} (hn : Odd n) (eq : ArithmeticFunction.sigma 1 n = 2 * n)
    (D : Finset ℕ) :
    L n ≤ ((∑ p ∈ n.primeFactors \ D, L (p ^ n.factorization p)) + 7) * (4:ℝ)^D.card := by
  have g := deletion_number hn le_rfl eq D
  have he : ∏ p ∈ n.primeFactors ∩ D, (4 * n.factorization p / (n.factorization p + (1:ℝ)))
      ≤ (4:ℝ)^D.card := by
    have h := prod_le_prod (s := n.primeFactors ∩ D)
      (f := fun p => 4 * n.factorization p / (n.factorization p + (1:ℝ)))
      (g := fun _ => (4:ℝ)) (fun _ _ => by positivity)
      (fun _ _ => (div_le_iff₀ (by positivity)).mpr (by linarith))
    rw [prod_const] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right))
  have h0 : 0 ≤ L 2 := L_nn (by decide)
  have h1 : 0 ≤ ∑ p ∈ n.primeFactors \ D, L (p ^ n.factorization p) :=
    sum_nonneg fun _ hp => L_nn (pow_pos (row_prime (mem_sdiff.mp hp).1).pos _)
  exact (le_trans (by linarith only [h0] : L n ≤ L n + L 2 + 6) g).trans
    (mul_le_mul (by linarith only [L_two]) he (prod_nonneg fun _ _ => by positivity)
      (by positivity))

end OPN.Table
