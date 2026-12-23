import Odd.LargePrimes
import Odd.HighRows
import Odd.QuadraticCount
import Odd.Absorb
import Odd.SmallPool

open Finset
noncomputable section
namespace OPN

def effectiveCount (s : ℕ) := Real.exp (3 * cutoff) + (2.9:ℝ) ^ s

lemma transfer_degree {X Y S : Finset ℕ} {a : ℕ} {u f : ℕ → ℕ}
    (inj : Set.InjOn (fun z => u z ^ (f z+1)) X)
    (h : ∀ z ∈ X, 2 ≤ u z ∧ 2 ≤ f z ∧ Rich (u z) (f z) S)
    (sub : Y ⊆ X) (eq : ∀ z ∈ Y, f z = a) {c : ℝ}
    (g : ∀ Z : Finset ℕ, (∀ x ∈ Z, 2 ≤ x ∧ Rich x a S) → (Z.card:ℝ) ≤ c) :
    (Y.card:ℝ) ≤ c := by
  rw [← card_image_of_injOn (base_injection inj sub (fun z hz t ht => (eq z hz).trans (eq t ht).symm))]
  apply g
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rw [← eq z hz]
  exact ⟨(h z (sub hz)).1, (h z (sub hz)).2.2⟩

lemma large_pool (B : BInput) {X S : Finset ℕ} (u f : ℕ → ℕ)
    (inj : Set.InjOn (fun z => u z ^ (f z+1)) X)
    (hr : cutoff < height S)
    (h : ∀ z ∈ X, 2 ≤ u z ∧ 2 ≤ f z ∧ Rich (u z) (f z) S) :
    (X.card:ℝ) ≤ 10^13 * (1.899:ℝ)^S.card := by
  rcases X.eq_empty_or_nonempty with he|⟨x₀,h₀⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have hS (p : ℕ) (hp : p ∈ S) : Nat.Prime p := by
    exact row_prime ((h x₀ h₀).2.2.sub hp)
  have hm (a : ℕ) (ha : 3 ≤ a) (hb : a ≤ 5) (Y : Finset ℕ) (hy : Y ⊆ X)
      (he : ∀ x ∈ Y, f x = a) : (Y.card:ℝ) ≤ 5 * (1.899:ℝ)^S.card := by
    apply transfer_degree inj h hy he
    exact fun Z => moderate_count B Z S (a := a) (d := if a = 3 then 11 else 7)
      (by split <;> omega) hS hr
  let U := (1.899:ℝ)^S.card
  have h1 : 1 ≤ U := one_le_pow₀ (by norm_num)
  refine le_trans ?_ (show (10^6 + 10^12)*U +
    (5*U + (5*U + (5*U + 1))) ≤ 10^13*U by linarith only [h1])
  apply count_cases X (fun x => f x = 2)
  · intro Y sy ey
    exact transfer_degree inj h sy ey (quadratic_count B hS hr)
  intro X3 s3 n3
  apply count_cases X3 (fun x => f x = 3)
  · exact fun Y s => hm 3 le_rfl (by decide) Y (s.trans s3)
  intro X4 s4 n4
  apply count_cases X4 (fun x => f x = 4)
  · exact fun Y s => hm 4 (by decide) (by decide) Y ((s.trans s4).trans s3)
  intro X5 s5 n5
  apply count_cases X5 (fun x => f x = 5)
  · exact fun Y s => hm 5 (by decide) le_rfl Y (((s.trans s5).trans s4).trans s3)
  intro X6 s6 n6
  apply high_count B X6 u f hr (inj.mono (s6.trans (s5.trans (s4.trans s3))))
  intro x hx
  have h5 := s6 hx
  have h4 := s5 h5
  have h3 := s4 h4
  obtain ⟨hp,ha,he⟩ := h x (s3 h3)
  exact ⟨hp,by have := n3 x h3; have := n4 x h4; have := n5 x h5; have := n6 x hx; omega,
    he⟩

def largeCount (s : ℕ) : ℝ := 10^13 * (2.899:ℝ)^s

def affordable (S : Finset ℕ) (x a : ℕ) : Prop := x.Prime ∧ 2 ≤ a ∧ cheap S x a

lemma large_values (B : BInput) {X S : Finset ℕ} {u f : ℕ → ℕ}
    (inj : Set.InjOn (fun z => u z ^ (f z+1)) X)
    (h : ∀ z ∈ X, 2 ≤ u z ∧ 2 ≤ f z ∧ cheap S (u z) (f z) ∧
                       cutoff < height (kept S (u z) (f z))) :
    (X.card:ℝ) ≤ largeCount S.card := by
  have g := count_sum X S.powerset (fun z => kept S (u z) (f z))
    (fun _ _ => mem_powerset.mpr inter_subset_right) (fun T => 10^13 * (1.899:ℝ)^T.card) (by
      intro T _ Z sz ez
      rcases Z.eq_empty_or_nonempty with he|⟨x,hx⟩
      · rw [he,card_empty,Nat.cast_zero]
        positivity
      have hr : cutoff < height T := by rw [← ez x hx]; exact (h _ (sz hx)).2.2.2
      apply large_pool B u f (inj.mono sz) hr
      intro y hy
      obtain ⟨p,a,c,e⟩ := h y (sz hy)
      rw [← ez y hy]
      exact ⟨p,a,kept_rich B p a c e⟩)
  rwa [← mul_sum,pool_sum,show (1:ℝ)+1.899 = 2.899 by norm_num] at g

lemma prime_injection {X : Finset ℕ} {f : ℕ → ℕ} (h : ∀ x ∈ X, Nat.Prime x) :
    Set.InjOn (fun z => id z ^ (f z+1)) X :=
  fun _ hx _ hy e => prime_eq_of_pow (h _ hx) (h _ hy) (Nat.succ_pos _) e

lemma large_count (B : BInput) {X S : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ X, affordable S x (f x) ∧ cutoff < height (kept S x (f x))) :
    (X.card:ℝ) ≤ largeCount S.card := by
  apply large_values B (S := S) (prime_injection (f := f) fun x hx => (h x hx).1.1)
  intro x hx
  obtain ⟨⟨p,a,c⟩,r⟩ := h x hx
  exact ⟨p.two_le,a,c,r⟩

lemma small_mass (B : BInput) {X S : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ X, affordable S x (f x) ∧ height (kept S x (f x)) ≤ cutoff) :
    (X.card:ℝ) ≤ Real.exp (2 * cutoff) ∧
      ∑ x ∈ X, L (x^(f x)) ≤ Real.exp (3 * cutoff) := by
  have row (x) (hx : x ∈ X) := small_base B (h _ hx).1.1.two_le (h _ hx).1.2.1
    (h _ hx).1.2.2 (h _ hx).2
  have hc := count_small X _ (fun x hx => (h x hx).1.1.pos) (fun x hx => (row x hx).1)
  refine ⟨hc,?_⟩
  have z := sum_le_sum (fun x hx => (row x hx).2)
  rw [sum_const,nsmul_eq_mul] at z
  have hd : 3 * cutoff ≤ Real.exp cutoff := by
    have e : 12 ≤ cutoff := by unfold cutoff; linarith only [budget_nn]
    rw [← add_halves cutoff,Real.exp_add]
    have h0 := Real.add_one_le_exp (cutoff/2)
    have lg : 0 ≤ cutoff/2+1 := by linarith only [e]
    nlinarith only [e,mul_self_le_mul_self lg h0,
      mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr e)]
  rw [show 3*cutoff = 2*cutoff+cutoff by ring, Real.exp_add]
  exact z.trans (mul_le_mul hc hd (mul_nonneg (by norm_num) cutoff_pos.le) (Real.exp_pos _).le)

theorem count_values (B : BInput) {Z S : Finset ℕ} {u f : ℕ → ℕ}
    (inj : Set.InjOn (fun z => u z ^ (f z+1)) Z)
    (h : ∀ z ∈ Z, 2 ≤ u z ∧ 2 ≤ f z ∧ cheap S (u z) (f z)) :
    (Z.card:ℝ) ≤ effectiveCount S.card := by
  refine le_trans ?_ (absorb_price S.card)
  apply count_cases Z (fun z => height (kept S (u z) (f z)) ≤ cutoff)
  · intro Y sy hy
    apply small_pool B (S := S) (inj.mono sy)
    intro x hx
    obtain ⟨p,a,c⟩ := h x (sy hx)
    exact ⟨p,a,c,hy x hx⟩
  intro Y sy hy
  apply large_values B (S := S) (inj.mono sy)
  intro x hx
  obtain ⟨p,a,c⟩ := h x (sy hx)
  exact ⟨p,a,c,lt_of_not_ge (hy x hx)⟩

theorem count_robust (B : BInput) {X S : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ X, affordable S x (f x)) :
    (X.card:ℝ) ≤ effectiveCount S.card := by
  apply count_values B (S := S) (prime_injection (f := f) fun x hx => (h x hx).1)
  intro x hx
  exact ⟨(h x hx).1.two_le,(h x hx).2⟩

theorem count_effective (B : BInput) {X S : Finset ℕ} {f : ℕ → ℕ}
    (h : Covered X S f) : (X.card:ℝ) ≤ effectiveCount S.card := by
  apply count_robust B (f := f)
  intro x hx
  obtain ⟨p,a,c⟩ := h x hx
  refine ⟨p,a,?_⟩
  rw [cheap,off_zero (geom_pos x (f x)) c]
  exact mul_nonneg (by norm_num) (L_nn (pow_pos p.pos _))

end OPN
