import Odd.BaseHeights
import Odd.Residues

open Finset
noncomputable section
namespace OPN

lemma upper_slice (S : Finset ℕ) (j : ℕ) (hj : j ≤ S.card) :
    ∃ T ⊆ S, T.card = j ∧ (j:ℝ) * (∑ p ∈ S, L p) ≤ (S.card:ℝ) * ∑ p ∈ T, L p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hj.eq_or_lt with he|ht
    · exact ⟨S,Subset.rfl,he.symm,by rw [he]⟩
    obtain ⟨p,hp,hmin⟩ := exists_min_image S L (card_pos.mp (by omega))
    obtain ⟨T,hT,hcard,hs⟩ := ih (S.erase p) (erase_ssubset hp)
      (by rw [card_erase_of_mem hp]; omega)
    have sb := hT.trans (erase_subset p S)
    refine ⟨T,sb,hcard,?_⟩
    have hu := sum_le_sum (s := T) fun i hi => hmin i (sb hi)
    rw [sum_const,nsmul_eq_mul,hcard] at hu
    rw [← add_sum_erase S L hp,← card_erase_add_one hp,Nat.cast_add,Nat.cast_one]
    linarith only [hs,hu]

lemma moderate_power {a d k : ℕ}
    (ha : (a = 3 ∧ d = 11) ∨ (4 ≤ a ∧ a ≤ 5 ∧ d = 7)) :
    (a:ℝ) ^ (d*k/20+1) ≤ 5 * (1.899:ℝ)^k := by
  have h1 : (a:ℝ) ≤ 5 := by exact_mod_cast (show a ≤ 5 by omega)
  have h2 : (a:ℝ)^d ≤ (1.899:ℝ)^20 := by
    rcases ha with ⟨rfl,rfl⟩|⟨_,_,rfl⟩
    · norm_num
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 7).trans (by norm_num)
  have h3 : (a:ℝ) ^ (d*k/20) ≤ (1.899:ℝ)^k := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm k 20,pow_mul (1.899:ℝ)]
    have h4 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    exact (pow_le_pow_right₀ h4 (Nat.div_mul_le_self _ 20)).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 k)
  rw [pow_succ']
  exact mul_le_mul h1 h3 (by positivity) (by norm_num)

lemma moderate_count (B : BInput) (X S : Finset ℕ) {a d : ℕ}
    (ha : (a = 3 ∧ d = 11) ∨ (4 ≤ a ∧ a ≤ 5 ∧ d = 7))
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hr : cutoff < L (primorial S))
    (h : ∀ x ∈ X, 2 ≤ x ∧ Rich x a S) :
    (X.card:ℝ) ≤ 5 * (1.899:ℝ)^S.card := by
  have hL := cutoff_pos.trans hr
  have hc : 0 < S.card := by
    by_contra! h0
    have hs := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    simp [hs,primorial,L_one] at hL
  have hd : d ≤ 11 := by omega
  have hi : d*S.card/20+1 ≤ S.card := by
    have := Nat.mul_le_mul_right S.card hd
    omega
  obtain ⟨T,hT,hk,hu⟩ := upper_slice S _ hi
  have ht : ∀ p ∈ T, Nat.Prime p := fun p hp => hS p (hT hp)
  have hlog (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
      L (primorial A) = ∑ p ∈ A, L p := L_prod A (fun _ hp => (hA _ hp).pos)
  rw [← hlog S hS,← hlog T ht] at hu
  have hl : (d:ℝ) * L (primorial S) ≤ 20 * L (primorial T) := by
    have hh : (d:ℝ)* S.card ≤ 20 * (↑(d*S.card/20+1) : ℝ) := by
      exact_mod_cast (show d*S.card ≤ 20*(d*S.card/20+1) by omega)
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < S.card by exact_mod_cast hc)).mp
    linarith only [hu,mul_le_mul_of_nonneg_right hh hL.le]
  have g : X.card ≤ a ^ T.card := by
    apply small_pattern ht
    intro x hx
    have hx0 := h x hx
    have q := level_between B hx0.1 hx0.2 hr ha
    unfold height at q
    refine ⟨(L_lt_iff (show 0 < x from lt_of_lt_of_le (by decide : 0 < 2) hx0.1) (primorial_pos ht)).mp (by linarith only [q,hl]),?_⟩
    intro p hp
    apply row_dvd
    change p ∈ pool x a
    exact hx0.2.sub (hT hp)
  rw [hk] at g
  exact le_trans (by exact_mod_cast g) (moderate_power ha)

end OPN
