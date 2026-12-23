import Odd.BaseHeights
import Odd.Cardinality

open Finset
noncomputable section
namespace OPN

lemma base_injection {X Y : Finset ℕ} {u f : ℕ → ℕ}
    (inj : Set.InjOn (fun z => u z ^ (f z+1)) X)
    (sub : Y ⊆ X) (hc : ∀ z ∈ Y, ∀ t ∈ Y, f z = f t) : Set.InjOn u Y := by
  intro z hz t ht he
  apply inj (sub hz) (sub ht)
  simp only [hc z hz t ht,he]

lemma small_length (B : BInput) {x a : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a)
    {S : Finset ℕ} (hc : cheap S x a) (hb : height (kept S x a) ≤ cutoff) :
    (a:ℝ) ≤ 6 * cutoff ∧ L x ≤ 1.5 * cutoff := by
  have h := (small_base B hx ha hc hb).2
  rw [L_pow] at h
  have hm : 0.5 ≤ L x := by
    refine le_trans ?_ (L_le (by decide : 0 < 2) hx)
    unfold L
    norm_num
    linarith [Real.log_two_gt_d9]
  have a2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) a)]
  · linarith only [h,mul_le_mul_of_nonneg_right a2 (by linarith : 0 ≤ L x)]

lemma small_pool (B : BInput) {Z S : Finset ℕ} {u f : ℕ → ℕ}
    (inj : Set.InjOn (fun z => u z ^ (f z+1)) Z)
    (h : ∀ z ∈ Z, 2 ≤ u z ∧ 2 ≤ f z ∧ cheap S (u z) (f z) ∧
                       height (kept S (u z) (f z)) ≤ cutoff) :
    (Z.card:ℝ) ≤ Real.exp (2*cutoff) := by
  let T := Icc 1 ⌊6*cutoff⌋₊
  have hs (z) (hz : z ∈ Z) := small_length B (h _ hz).1 (h _ hz).2.1
    (h _ hz).2.2.1 (h _ hz).2.2.2
  have hf (z) (hz : z ∈ Z) : f z ∈ T :=
    mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (h z hz).2.1, Nat.le_floor (hs z hz).1⟩
  have hc : (T.card:ℝ) ≤ Real.exp (cutoff/2) := by
    unfold T
    rw [Nat.card_Icc,Nat.add_sub_cancel,show cutoff/2=cutoff/4+cutoff/4 by ring,Real.exp_add]
    have hp : 100 ≤ cutoff := by unfold cutoff; linarith only [budget_nn]
    apply (Nat.floor_le (by linarith : 0 ≤ 6 * cutoff)).trans
    have z := mul_self_le_mul_self (by linarith : 0 ≤ cutoff/4+1) (Real.add_one_le_exp _)
    nlinarith only [z,hp,mul_nonneg (sub_nonneg.mpr hp) cutoff_pos.le]
  rw [show 2*cutoff=cutoff/2+1.5*cutoff by ring,Real.exp_add]
  refine le_trans (count_uniform Z T f hf (Real.exp (1.5*cutoff)) ?_)
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  intro Y sub hy
  rw [← card_image_of_injOn (base_injection inj sub hy)]
  apply count_small
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact lt_of_lt_of_le (by decide : 0 < 2) (h z (sub hz)).1
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (hs z (sub hz)).2

end OPN
