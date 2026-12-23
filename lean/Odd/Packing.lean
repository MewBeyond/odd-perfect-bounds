import Odd.WordCount
import Mathlib.Algebra.BigOperators.Field

open Finset
noncomputable section
namespace OPN

def massAt (n p : ℕ) : ℝ := (n.factorization p:ℝ) * L p

lemma mass_sum {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    ∑ p : ↥S, massAt n p = L n := by
  have z : ∑ p ∈ n.primeFactors, massAt n p = ∑ p ∈ S, massAt n p := by
    refine sum_subset hs fun p _ hp => ?_
    have hv : n.factorization p = 0 := by
      by_contra h
      exact hp (Finsupp.mem_support_iff.mpr h)
    simp [massAt,hv]
  rw [← sum_subtype S (fun _ => Iff.rfl) (massAt n),← z]
  have e := L_prod n.primeFactors (fun p hp => pow_pos (row_prime hp).pos (n.factorization p))
  rw [row_factor hn.ne'] at e
  simpa only [massAt,L_pow] using e.symm

lemma mass_sparse {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ p : ↥S, massAt n p ≤ L n := by
  let T := S ∪ n.primeFactors
  have sub : n.primeFactors ⊆ T := subset_union_right
  rw [← mass_sum hn sub,← sum_subtype S (fun _ => Iff.rfl) (massAt n),
    ← sum_subtype T (fun _ => Iff.rfl) (massAt n)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun p hp _ =>
    mul_nonneg (Nat.cast_nonneg _) (L_nn ((mem_union.mp hp).elim
      (fun u => (hS _ u).pos) (fun u => (row_prime u).pos))))

def height (S : Finset ℕ) := L (primorial S)

lemma height_sum {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ p : ↥S, L p = height S := by
  rw [← sum_subtype S (fun _ => Iff.rfl) L]
  exact (L_prod S (fun _ h => (hS _ h).pos)).symm

lemma pool_large_nonempty {S : Finset ℕ} (hr : 0 < height S) :
    0 < S.card := by
  by_contra! h0
  have hs := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
  simp [height,hs,primorial,L_one] at hr

lemma mass_unit {n p : ℕ} (h : p ∈ n.primeFactors) : L p ≤ massAt n p :=
  le_mul_of_one_le_left (L_nn (row_prime h).pos) (by exact_mod_cast row_pos h)

def fits (S : Finset ℕ) (n : ℕ) (c : ↥S → ℕ) :=
  ∀ p : ↥S, (c p:ℝ) * height S ≤ 100 * S.card * (massAt n p - L p)

lemma high_capacity {S : Finset ℕ} (hr : 0 < height S) {n : ℕ}
    (hp : S ⊆ n.primeFactors) (hl : 1.9 * height S ≤ ∑ p : ↥S, massAt n p) :
    ∃ c : ↥S → ℕ, (∑ p, c p) = 89 * S.card ∧ fits S n c := by
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ h => row_prime (hp h)
  let a (p : ↥S) := 100 * (S.card:ℝ) * (massAt n p - L p) / height S
  let f (p : ↥S) := ⌊a p⌋₊
  have ht : 90 * (S.card:ℝ) ≤ ∑ p, a p := by
    unfold a
    rw [← sum_div, ← mul_sum,sum_sub_distrib,height_sum hS,
      le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg S.card (α := ℝ))]
  have hfloor := sum_le_sum (s := univ) fun p _ => (Nat.lt_floor_add_one (a p)).le
  change ∑ p, a p ≤ ∑ p, ((f p:ℝ) + 1) at hfloor
  rw [sum_add_distrib, ← Nat.cast_sum, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul,mul_one] at hfloor
  have h : 89 * S.card ≤ ∑ p, f p := by
    exact_mod_cast (show 89*(S.card:ℝ) ≤ ↑(∑ p, f p) by linarith only [ht,hfloor])
  obtain ⟨c,hc,he⟩ := trim_capacity univ f _ h
  refine ⟨c,he,fun p => ?_⟩
  have hm := sub_nonneg.mpr (mass_unit (hp p.property))
  have u : 0 ≤ a p := by unfold a; positivity
  exact (le_div_iff₀ hr).mp ((Nat.cast_le.mpr (hc p)).trans (Nat.floor_le u))

lemma common_mass {S X : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hr : 0 < height S) (n : ℕ → ℕ)
    (hc : ∀ x ∈ X, S ⊆ (n x).primeFactors ∧
      1.9 * height S ≤ ∑ p : ↥S, massAt (n x) p) :
    ∃ Y ⊆ X, ∃ w : ↥S → ℝ, (∀ p, 0 ≤ w p) ∧ ∑ p, w p = 1.09 * height S ∧
      (∀ x ∈ Y, ∀ p, w p ≤ massAt (n x) p.val) ∧
      (X.card:ℝ) ≤ 90 * S.card * (80/79:ℝ)^(9*S.card) * Y.card := by
  classical
  have data (x) (hx : x ∈ X) := high_capacity hr (hc x hx).1 (hc x hx).2
  let v := fun x => if h : x ∈ X then Classical.choose (data x h) else fun _ => 0
  have g (x) (hx : x ∈ X) : ∑ i, v x i = 89 * S.card ∧ fits S (n x) (v x) := by
    unfold v
    rw [dif_pos hx]
    exact Classical.choose_spec (data x hx)
  have h0 := pool_large_nonempty hr
  have h1 : (0:ℝ) < S.card := by exact_mod_cast h0
  obtain ⟨Y,sub,c,tot,dom,size⟩ := shared_word X v (9*S.card) (by rw [Fintype.card_coe]; exact h0)
    (fun x hx => by rw [Fintype.card_coe,(g x hx).1]; omega)
    (fun x hx p => by
      rw [Fintype.card_coe]
      refine (single_le_sum (fun j _ => Nat.zero_le (v x j)) (mem_univ p)).trans ?_
      rw [(g x hx).1]; omega)
  rw [Fintype.card_coe] at size
  let w (p : ↥S) := L p + (c p:ℝ)*height S/(100*S.card)
  refine ⟨Y,sub,w,fun i => add_nonneg (L_nn (hS _ i.property).pos) (by positivity),?_,?_,size⟩
  · unfold w
    rw [sum_add_distrib,height_sum hS,← sum_div,← sum_mul,← Nat.cast_sum,tot,Nat.cast_mul]
    push_cast
    field_simp
    ring
  intro x hx p
  unfold w
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dom x hx p)) hr.le).trans
    (((g x (sub hx)).2 p).trans_eq (mul_comm _ _))

end OPN
