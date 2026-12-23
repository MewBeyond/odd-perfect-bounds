import Odd.IndexFlow
import Odd.Removal
import Odd.Deletion

open Finset
noncomputable section
namespace OPN

def amplification (D : ℕ → ℝ) (s : ℕ) : ℝ :=
  Real.exp ((2+D (s+1))*Real.log 4)

def peeledIndex (n q : ℕ) (S : Finset ℕ) := stripped S (componentIndex n q)

lemma amp_pos (D : ℕ → ℝ) (s : ℕ) : 0 < amplification D s := Real.exp_pos _

lemma no_more {D : ℕ → ℝ} (mono : Monotone D)
    (S Z : Finset ℕ) (p q : ℕ) (h : (Z.card:ℝ) ≤ D (insert q S).card) :
    (4:ℝ)^(insert p (insert q Z)).card ≤ amplification D S.card := by
  have lo : ((insert p (insert q Z)).card:ℝ) ≤ 2 + D (S.card+1) := by
    have g : (insert p (insert q Z)).card ≤ 2 + Z.card := by
      have := card_insert_le p (insert q Z)
      have := card_insert_le q Z
      omega
    exact le_trans (by exact_mod_cast g : ((insert p (insert q Z)).card:ℝ) ≤ 2 + Z.card)
      (add_le_add le_rfl (h.trans (mono (card_insert_le ..))))
  have l := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right lo
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)))
  rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)] at l

lemma transfer_removal {D : ℕ → ℝ} {c E : ℝ} (g : Removal D c E) (mono : Monotone D)
    (hc : 0 ≤ c) {n q : ℕ} (H : opn n) (hq : q ∈ n.primeFactors) (S : Finset ℕ) :
    L n ≤ (7+E+c*L (peeledIndex n q S)) * amplification D S.card := by
  obtain ⟨p,hp⟩ := H.special_exists
  let X := (n.primeFactors.erase q).erase p
  have sub : X ⊆ n.primeFactors.erase q := erase_subset ..
  have ht (x) (hx : x ∈ X) : x.Prime ∧ 2 ≤ n.factorization x := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hx
    exact ⟨row_prime (mem_erase.mp hv).2,
      H.many_powers hp (mem_erase.mpr ⟨hne,(mem_erase.mp hv).2⟩)⟩
  obtain ⟨Z,_,hz,he⟩ := g (insert q S) X n.factorization ht
  let Y := insert p (insert q Z)
  have ey : n.primeFactors \ Y = X \ Z := by
    ext x
    simp [Y,X]
    tauto
  have e := Table.deletion_four H.1 H.2 Y
  rw [ey] at e
  have inc := mul_le_mul_of_nonneg_left (H.limited_flow hq S X sub) hc
  have lo : 0 ≤ ∑ x ∈ X \ Z, L (x ^ n.factorization x) :=
    sum_nonneg fun x hx => L_nn (pow_pos (ht x (mem_sdiff.mp hx).1).1.pos _)
  refine e.trans (le_trans (mul_le_mul_of_nonneg_left (no_more mono S Z p q hz)
    (add_nonneg lo (by norm_num))) ?_)
  refine mul_le_mul_of_nonneg_right ?_ (amp_pos _ _).le
  unfold peeledIndex
  linarith only [inc,he]

theorem effective_spread (B : BInput) {n q : ℕ} (H : opn n)
    (hq : q ∈ n.primeFactors) (S : Finset ℕ) :
    L n ≤ (7 + Real.exp (3*cutoff) + 10^8 * L (peeledIndex n q S)) *
      amplification largeCount S.card :=
  transfer_removal (effective_removal B)
    (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (show (1:ℝ) ≤ 2.899 by norm_num) h) (by positivity)) (by norm_num) H hq S

theorem subexp_spread (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n q : ℕ}, opn n → q ∈ n.primeFactors → ∀ S : Finset ℕ,
      L n ≤ (7 + 3 * L (peeledIndex n q S)) * amplification (fun s => A*b^s) S.card := by
  obtain ⟨A,ha,g⟩ := subexp_removal V hb
  refine ⟨A,ha,?_⟩
  intro n q H hq S
  simpa only [add_zero] using transfer_removal g
    (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le h) ha.le)
    (by norm_num) H hq S

end OPN
