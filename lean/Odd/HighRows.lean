import Odd.BaseHeights
import Odd.Cardinality

open Finset
noncomputable section
namespace OPN

structure High (x a R d : ℕ) : Prop where
  positive : 0 < x
  rpos : 0 < R
  pos : 0 < d
  value : x^(a+1) = R*d + 1
  xlog : L x ≤ 0.201 * L R
  dlog : L d ≤ 0.403 * L R
  large : cutoff < L R

lemma build_high (B : BInput) {x a : ℕ} {S : Finset ℕ} (hx : 2 ≤ x) (ha : 6 ≤ a)
    (he : Rich x a S) (hr : cutoff < height S) :
    ∃ d, High x a (primorial S) d := by
  have x0 : 0 < x := by omega
  let R := primorial S
  have sub := he.sub
  have div : R ∣ rad (geom x a) := prod_dvd_prod_of_subset S _ (fun i => i) sub
  obtain ⟨v,hv⟩ := div.trans (rad_dvd _)
  have hR : 0 < R := primorial_pos (fun _ h => row_prime (sub h))
  have hv0 : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ geom_pos x a : 0 < R*v)
  have hp := mul_pos hv0 (show 0 < x-1 by omega)
  have e : x^(a+1) = R * (v * (x-1)) + 1 := by
    rw [← geom_mul x a x0, hv,mul_assoc]
  have hx0 := level_high B hx ha he hr
  refine ⟨_,x0,hR,hp,e,hx0,?_,hr⟩
  have z := geom_abc B hx a
  rw [e] at z
  have hh := he.radical
  unfold height at hr hh hx0
  unfold R at e hR z
  have g := L_le (mul_pos hR hp) (Nat.le_succ _)
  rw [L_mul hR hp] at g
  unfold eps at z
  unfold cutoff at hr
  linarith only [z,hx0,g,hr,budget_nn,hh]

variable {x a R d y b D : ℕ}

lemma High.no_less (B : BInput) (u : High x a R d) (v : High y b R D)
    (lt : d < D) : False := by
  have e : D-d + d*y^(b+1) = D*x^(a+1) := by
    rw [v.value,u.value]
    have z := Nat.sub_add_cancel lt.le
    linarith only [z]
  have dpos := Nat.sub_pos_of_lt lt
  have xx := pow_pos u.positive (a+1)
  have yy := pow_pos v.positive (b+1)
  have hd := mul_pos u.pos v.pos
  have hdx := mul_pos hd u.positive
  have g := B.sum dpos (mul_pos u.pos yy) e (mul_pos hdx v.positive) (by
    intro p hp h
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
      exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
    rcases hp.dvd_mul.mp h with h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _) _)
  have h0 := L_le (mul_pos u.rpos u.pos) (show R*d ≤ x^(a+1) by rw [u.value]; omega)
  rw [L_mul u.rpos u.pos] at h0
  rw [L_mul v.pos xx,L_mul hdx v.positive,L_mul hd u.positive,L_mul u.pos v.pos] at g
  have hr := u.large
  unfold cutoff at hr
  unfold eps at g
  linarith only [g,hr,budget_nn,h0,u.xlog,v.xlog,u.dlog,v.dlog,L_le dpos (Nat.sub_le D d)]

lemma high_unique (B : BInput) (u : High x a R d) (v : High y b R D) :
    x^(a+1) = y^(b+1) := by
  rcases lt_trichotomy d D with h|h|h
  · exact (High.no_less B u v h).elim
  · rw [u.value,v.value,h]
  · exact (High.no_less B v u h).elim

lemma high_count (B : BInput) (X : Finset ℕ) (u f : ℕ → ℕ) {S : Finset ℕ}
    (hr : cutoff < height S)
    (inj : Set.InjOn (fun z => u z ^ (f z+1)) X)
    (h : ∀ z ∈ X, 2 ≤ u z ∧ 6 ≤ f z ∧ Rich (u z) (f z) S) : (X.card:ℝ) ≤ 1 := by
  apply count_one
  intro x hx y hy he
  obtain ⟨_,r⟩ := build_high B (h x hx).1 (h x hx).2.1 (h x hx).2.2 hr
  obtain ⟨_,s⟩ := build_high B (h y hy).1 (h y hy).2.1 (h y hy).2.2 hr
  exact he.ne (inj hx hy (high_unique B r s))

end OPN
