import Odd.Envelope

open Finset
noncomputable section
namespace OPN

lemma linear_case {u w ε A : ℝ} (he : 0 < ε) (ha : 0 < A)
    (g : u ≤ 2*A*(2+w)) (l : 8*A ≤ u)
    (m : (32*A^2/ε)^2 ≤ u) : u * Real.log u ≤ ε*w^2 := by
  have p : 0 < u := lt_of_lt_of_le (by positivity) l
  have r := Real.sq_sqrt p.le
  have t := Real.sqrt_pos_of_pos p
  have l1 := Real.log_le_sub_one_of_pos t
  rw [Real.log_sqrt p.le] at l1
  have b : 32*A^2/ε ≤ Real.sqrt u := by nlinarith only [m,r,t]
  have b' := (div_le_iff₀ he).mp b
  have a : 16*A^2*Real.log u ≤ ε*u := by
    linarith only [mul_le_mul_of_nonneg_left l1 (sq_nonneg A),sq_nonneg A,
      mul_le_mul_of_nonneg_right b' t.le,congrArg (ε * ·) r]
  have f : u ≤ 4*A*w := by linarith only [g,l]
  have c := pow_le_pow_left₀ p.le f 2
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 16*A^2)).mp
  linarith only [mul_le_mul_of_nonneg_right a p.le,mul_le_mul_of_nonneg_left c he.le]

lemma quadratic_case {u w m ε : ℝ} (he : 0 < ε) (p : 0 < u)
    (hw : 0 ≤ w) (hm : 0 ≤ m) (c : m * Real.log (2+w) ≤ 4 * (2+w))
    (g : u ≤ 2*(ε/128)*w*m) (l : 2*ε ≤ u) (h : (16*(ε/128))^2 ≤ u) :
    u * Real.log u ≤ ε*w^2 := by
  have w2 : 2 ≤ w := by
    by_contra! e
    have mc : m ≤ 32 := by
      linarith only [c,mul_le_mul_of_nonneg_left (price_log hw).1 hm,e]
    have a := mul_le_mul e.le mc hm (by norm_num)
    linarith only [l,g,he,mul_le_mul_of_nonneg_left a he.le]
  have left : u * Real.log (2+w) ≤ (8*(ε/128))*(2+w)^2 := by
    have hn := Real.log_nonneg (show 1 ≤ 2+w by linarith)
    have t := mul_le_mul_of_nonneg_right g hn
    have e := mul_le_mul_of_nonneg_left c (mul_nonneg he.le hw)
    linarith only [t,e,mul_nonneg he.le hw,he]
  have h' : (2*(8*(ε/128)))^2 ≤ u := by ring_nf at h ⊢; exact h
  have a := radical_gain p hw (by positivity : 0 < 8*(ε/128)) left h'
  have b := pow_le_pow_left₀ (show 0 ≤ 2+w by positivity) (by linarith : 2+w ≤ 2*w) 2
  linarith only [a,mul_le_mul_of_nonneg_left b he.le]

/-- The radical height dominates every fixed multiple of the root scale
uniformly over the choice of the component and the deleted labels. -/
theorem index_divergence (V : VInput) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ {n q : ℕ}, opn n → q ∈ n.primeFactors → U ≤ L n →
      ∀ S : Finset ℕ, S.card ≤ s →
      L n * Real.log (L n) ≤ ε * (L (rad (peeledIndex n q S)))^2 := by
  obtain ⟨A,ha,g⟩ := arbitrary_weight V s (by positivity : 0 < ε/128)
  refine ⟨8*A + (32*A^2/ε)^2 + 2*ε + (16*(ε/128))^2,by positivity,?_⟩
  intro n q H hq hu S hs
  rw [← W_eq]
  rcases le_total (L n) (2*A*(2+W n q S)) with l|l
  · exact linear_case he ha l (by linarith [sq_nonneg (16*(ε/128)),sq_nonneg (32*A^2/ε)])
      (by linarith [sq_nonneg (16*(ε/128))])
  refine quadratic_case he (zero_lt_one.trans_le H.log_ge) (W_nonneg ..)
    (Nat.cast_nonneg (receivers n q S).card)
    (cardinal_price _ (fun _ hx => (receiver_prime hx).pos)) ?_ ?_ ?_
  · linarith only [g H hq S hs,l]
  · linarith only [ha,hu,sq_nonneg (16*(ε/128)),sq_nonneg (32*A^2/ε)]
  linarith only [he,ha,hu,sq_nonneg (32*A^2/ε)]

end OPN
