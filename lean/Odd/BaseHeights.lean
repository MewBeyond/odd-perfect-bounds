import Odd.BInput
import Odd.Split

open Finset
noncomputable section
namespace OPN

def pool (x a : ℕ) := (geom x a).primeFactors

def cutoff : ℝ := 10^6 * (1 + budget)

lemma cutoff_pos : 0 < cutoff := by unfold cutoff; linarith only [budget_nn]

lemma geom_abc (B : BInput) {x : ℕ} (hx : 2 ≤ x) (a : ℕ) :
    L (x^(a+1)) ≤ budget + (1+eps) * (L (rad (geom x a)) + 2*L x) := by
  have h0 : 0 < x := by omega
  have h1 : 0 < x-1 := by omega
  have hr := rad_pos (geom x a)
  have he : 1 + geom x a * (x-1) = x^(a+1) := by rw [add_comm,geom_mul _ _ h0]
  have g := B.sum Nat.one_pos (mul_pos (geom_pos x a) h1) he
    (mul_pos (mul_pos hr h1) h0) (by
      intro p hp h
      rcases hp.dvd_mul.mp h with h|h
      · refine dvd_mul_of_dvd_left ?_ _
        rcases hp.dvd_mul.mp h with h|h
        · exact dvd_mul_of_dvd_left (dvd_rad_of_dvd hp (geom_pos x a) h) _
        · exact dvd_mul_of_dvd_right h _
      exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _)
  rw [L_one,zero_add,L_mul (mul_pos hr h1) h0,L_mul hr h1] at g
  unfold eps at *
  linarith only [g,L_le h1 (Nat.sub_le x 1)]

lemma geom_log (B : BInput) {x R a : ℕ} (hx : 2 ≤ x)
    (he : rad (geom x a) = R) :
    ((a:ℝ)-1-2*eps) * L x ≤ budget + (1+eps) * L R := by
  have g := geom_abc B hx a
  rw [he,L_pow,Nat.cast_add,Nat.cast_one] at g
  linarith only [g]


def kept (S : Finset ℕ) (x a : ℕ) := pool x a ∩ S

def cheap (S : Finset ℕ) (x a : ℕ) := off S (geom x a) ≤ 0.00000001 * L (x^a)

structure Rich (x a : ℕ) (T : Finset ℕ) : Prop where
  sub : T ⊆ pool x a
  radical : L (rad (geom x a)) ≤ 1.000001 * height T
  mass : L (x^a) - 0.000001 * height T ≤ ∑ p : ↥T, massAt (geom x a) p

lemma kept_price (B : BInput) {x a : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a)
    {S : Finset ℕ} (hc : cheap S x a) :
    0.499 * L (x^a) ≤ budget + (1+eps) * height (kept S x a) := by
  have z := geom_log B hx (a := a) rfl
  have g : L (rad (geom x a)) ≤ height (kept S x a) + off S (geom x a) :=
    radical_split S (geom_pos _ _)
  have le : (2:ℝ) ≤ a := by exact_mod_cast ha
  unfold cheap at hc
  rw [L_pow] at hc ⊢
  unfold eps at *
  linarith only [z,g,hc,L_nn (by omega : 0 < x),mul_le_mul_of_nonneg_right le (L_nn (by omega : 0 < x))]

lemma small_base (B : BInput) {x a : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a)
    {S : Finset ℕ} (hc : cheap S x a) (hb : height (kept S x a) ≤ cutoff) :
    L x ≤ 2 * cutoff ∧ L (x^a) ≤ 3 * cutoff := by
  have g := kept_price B hx ha hc
  unfold eps at g
  have u : L (x^a) ≤ 3 * cutoff := by
    unfold cutoff at *
    linarith only [g,hb,budget_nn]
  refine ⟨?_,u⟩
  rw [L_pow] at u
  have hn : (2:ℝ) ≤ a := by exact_mod_cast ha
  linarith only [u,cutoff_pos,mul_le_mul_of_nonneg_right hn (L_nn (by omega : 0 < x))]

lemma kept_rich (B : BInput) {x a : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a)
    {S : Finset ℕ} (hc : cheap S x a) (hb : cutoff < height (kept S x a)) :
    Rich x a (kept S x a) := by
  have g := kept_price B hx ha hc
  unfold eps at g
  have h : off S (geom x a) ≤ 0.000001 * height (kept S x a) := by
    unfold cutoff at hb
    unfold cheap at hc
    linarith only [g,hb,hc,budget_nn]
  refine ⟨inter_subset_left,?_,?_⟩
  · have z : L (rad (geom x a)) ≤ height (kept S x a) + off S (geom x a) :=
      radical_split S (geom_pos _ _)
    linarith only [z,h]
  rw [← sum_subtype (kept S x a) (fun _ => Iff.rfl) (massAt (geom x a)),kept,pool,on_inter]
  unfold off kept pool at h
  linarith only [h,L_le (pow_pos (show 0 < x by omega) a) (pow_lt_geom (by omega : 0 < a)).le]

lemma rich_bound (B : BInput) {x a : ℕ} {S : Finset ℕ} (hx : 2 ≤ x)
    (he : Rich x a S) :
    ((a:ℝ)-1-2*eps) * L x ≤ budget + (1+eps) * (1.000001 * height S) :=
  (geom_log B hx rfl).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he.radical (by norm_num [eps])))

lemma level_two (B : BInput) {x : ℕ} {S : Finset ℕ} (hx : 2 ≤ x)
    (he : Rich x 2 S) (hr : cutoff < height S) :
    L x ≤ 1.00001 * height S := by
  have h := rich_bound B hx he
  norm_num only [Nat.cast_ofNat,eps] at h
  unfold cutoff at hr
  linarith only [h,hr,budget_nn]

lemma level_between (B : BInput) {x a d : ℕ} {S : Finset ℕ} (hx : 2 ≤ x)
    (he : Rich x a S) (hr : cutoff < height S)
    (ha : (a = 3 ∧ d = 11) ∨ (4 ≤ a ∧ a ≤ 5 ∧ d = 7)) :
    20 * L x < d * height S := by
  have h := rich_bound B hx he
  unfold eps at h
  unfold cutoff at hr
  rcases ha with ⟨rfl,rfl⟩|⟨ha,_,rfl⟩
  · push_cast at h ⊢
    linarith only [h,hr,budget_nn]
  · have hn : (4:ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    linarith only [h,hr,budget_nn,mul_le_mul_of_nonneg_right hn (L_nn (show 0 < x by omega))]

lemma level_high (B : BInput) {x a : ℕ} {S : Finset ℕ} (hx : 2 ≤ x) (ha : 6 ≤ a)
    (he : Rich x a S) (hr : cutoff < height S) :
    L x ≤ 0.201 * height S := by
  have h := rich_bound B hx he
  have hn : (6:ℝ) ≤ a := by exact_mod_cast ha
  unfold eps at h
  unfold cutoff at hr
  linarith only [h,hr,budget_nn,mul_le_mul_of_nonneg_right hn (L_nn (show 0 < x by omega))]

end OPN
