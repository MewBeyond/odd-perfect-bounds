import Odd.Receivers

open Finset
noncomputable section
namespace OPN

def highCut (w : ℝ) := 2*cutoff+20*w

lemma highCut_pos {w : ℝ} (hw : 0 ≤ w) : 0 < highCut w := by
  have := cutoff_pos
  unfold highCut
  positivity

lemma radical_account (U : Finset ℕ) (x a : ℕ) :
    L (rad (geom x a)) = height (kept U x a) + leakage U x a := by
  have h := sum_sdiff (f := L) (inter_subset_left
    (s₁ := (geom x a).primeFactors) (s₂ := U))
  rw [sdiff_inter_self_left] at h
  unfold height primorial kept pool leakage weightOf
  rw [L_rad,L_prod _ (fun i hi => (row_prime (mem_inter.mp hi).1).pos)]
  exact h.symm.trans (add_comm ..)

lemma high_lift (B : BInput) {x a : ℕ} {U : Finset ℕ} {w : ℝ}
    (hp : x.Prime) (hx : L x ≤ w) (hu : leakage U x a ≤ w)
    (hg : highCut w < L (x^a)) :
    ∃ d, High x a (primorial (kept U x a)) d := by
  let T := kept U x a
  let R := primorial T
  have sub : T ⊆ (geom x a).primeFactors := inter_subset_left
  have div : R ∣ rad (geom x a) := prod_dvd_prod_of_subset T _ (fun i => i) sub
  obtain ⟨v,hv⟩ := div.trans (rad_dvd _)
  have hR : 0 < R := primorial_pos (fun _ h => row_prime (sub h))
  have h0 : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ geom_pos x a : 0 < R*v)
  have hd := mul_pos h0 (show 0 < x-1 by have := hp.two_le; omega)
  have e : x^(a+1) = R * (v * (x-1)) + 1 := by rw [← geom_mul x a hp.pos,hv,mul_assoc]
  have z := geom_abc B hp.two_le a
  rw [radical_account,pow_succ,L_mul (pow_pos hp.pos _) hp.pos] at z
  change L (x ^ a) + L x ≤ budget + (1+eps) * (L R + leakage U x a + 2*L x) at z
  have eq := L_le (mul_pos hR hd) (show R*(v*(x-1)) ≤ x^(a+1) by rw [e]; omega)
  rw [L_mul hR hd,pow_succ, L_mul (pow_pos hp.pos _) hp.pos] at eq
  unfold highCut cutoff at hg
  unfold eps at z
  refine ⟨_,hp.pos,hR,hd,e,?_,?_,?_⟩
  · change L x ≤ 0.201 * L R
    linarith only [z,hx,hu,hg,budget_nn,L_nonneg x]
  · change L _ ≤ 0.403 * L R
    linarith only [eq,z,hx,hu,hg,budget_nn,L_nonneg x]
  · change cutoff < L R
    unfold cutoff
    linarith only [z,hx,hu,hg,budget_nn,L_nonneg x]

variable {n q : ℕ}

lemma high_bound (B : BInput) (H : opn n) (hq : q ∈ n.primeFactors) (S : Finset ℕ) :
    (heavy n q S (highCut (W n q S))).card ≤ 2^(S.card+1) := by
  let U := insert q S
  let X := heavy n q S (highCut (W n q S))
  let f := fun x => kept U x (n.factorization x)
  have p (x) (hx : x ∈ X) := receiver_prime (mem_filter.mp hx).1
  have h (x) (hx : x ∈ X) := high_lift B (p x hx) (receiver_le (mem_filter.mp hx).1)
    (H.env_leak hq S (H.heavy_mem hq (highCut_pos (W_nonneg ..)).le hx)) (mem_filter.mp hx).2
  have hf : Set.MapsTo f X U.powerset := fun _ _ => mem_powerset.mpr inter_subset_right
  have hi : Set.InjOn f X := by
    intro x hx y hy he
    obtain ⟨d,r⟩ := h x hx
    obtain ⟨e,s⟩ := h y hy
    change kept U x _ = kept U y _ at he
    rw [he] at r
    exact prime_eq_of_pow (p x hx) (p y hy) (Nat.succ_pos _) (high_unique B r s)
  have g := card_le_card_of_injOn f hf hi
  rw [card_powerset] at g
  exact le_trans g (Nat.pow_le_pow_right (by decide) (card_insert_le ..))

lemma sparse_bound (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n q : ℕ}, opn n → q ∈ n.primeFactors → ∀ S : Finset ℕ,
      ((heavy n q S (6 * W n q S)).card:ℝ) ≤ A * b^(S.card+1) := by
  obtain ⟨A,ha,g⟩ := count_leaky V (by norm_num : 0 < (1:ℝ)/2) hb
  refine ⟨A,ha,?_⟩
  intro n q H hq S
  refine le_trans (g (insert q S) _ n.factorization ?_)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (card_insert_le ..)) ha.le)
  intro x hx
  have hm := H.heavy_mem hq (mul_nonneg (by norm_num) (W_nonneg ..)) hx
  obtain ⟨he,u⟩ := mem_filter.mp hx
  refine ⟨receiver_prime he,?_⟩
  rw [powerPart,L_pow] at u
  linarith only [H.env_leak hq S hm,receiver_le he,u,W_nonneg n q S]

end OPN
