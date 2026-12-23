import Odd.Surds

/-! Elementary norm separation. No independence of radicals is assumed. -/

open Finset
noncomputable section
namespace OPN.Chain

lemma integral_gap {x y : ℝ} (hx : ∃ n : ℕ, x = n) (hy : ∃ n : ℕ, y = n) (h : x ≠ y) :
    1 ≤ |x-y| := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun g => h (congrArg _ g)) with g|g
  · have b : (i:ℝ)+1 ≤ j := by exact_mod_cast g
    exact le_trans (by linarith only [b]) (neg_le_abs _)
  have b : (j:ℝ)+1 ≤ i := by exact_mod_cast g
  exact le_trans (by linarith only [b]) (le_abs_self _)

def combined (a b c d : ℝ) := a*a + c*c + b*d + b*d

lemma paired_product (a b c d : ℝ) :
    combined a b c d - combined b a d c = (a+b-(c+d)) * (a-c-(b-d)) := by
  unfold combined
  ring

lemma paired_upper {a b c d M : ℝ} (aa : 0 ≤ a) (ab : 0 ≤ b)
    (ac : 0 ≤ c) (ad : 0 ≤ d) (h : a+b+(c+d) ≤ M) :
    combined a b c d + combined b a d c ≤ M^2 := by
  unfold combined
  nlinarith only [mul_nonneg (add_nonneg aa ac) (add_nonneg ab ad),
    pow_le_pow_left₀ (by positivity) h 2]

variable {G : Finset (Finset ℕ)} {x y M : ℝ}

lemma root_gap (k : ℕ) (h : Classes G) (hk : G.card ≤ k)
    (hx : Surds G x) (hy : Surds G y) (hne : x ≠ y)
    (hm : 1 ≤ M) (hxy : x+y ≤ M) : 1 ≤ |x-y| * M^(k-1) := by
  induction k using Nat.strong_induction_on generalizing G x y M with
  | h k ih =>
    by_cases e : ∀ s ∈ G, ∀ p, p ∉ s
    · exact one_le_mul_of_one_le_of_one_le (integral_gap (hx.whole e) (hy.whole e) hne)
        (one_le_pow₀ hm)
    push Not at e
    obtain ⟨s,hs,p,hp⟩ := e
    have ho := h.omit p
    let t := (omitted G p).card
    have tp : 0 < t := ho.pos
    have ht : 2*t ≤ k := (h.half hs hp).trans hk
    obtain ⟨a,b,ha,hb,rfl⟩ := hx.separate p
    obtain ⟨c,d,hc,hd,rfl⟩ := hy.separate p
    have aa := ha.nn
    have ab := hb.nn
    have ac := hc.nn
    have ad := hd.nn
    by_cases z : a-c = b-d
    · have u : a ≠ c := fun u => hne (by linarith only [u,z])
      have e1 := ih t (by omega) ho le_rfl ha hc u hm (by linarith only [hxy,ab,ad])
      have ab1 : |a-c| ≤ |a+b-(c+d)| := by
        rw [show a+b-(c+d) = 2*(a-c) by linarith only [z],abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith only [abs_nonneg (a-c)]
      exact e1.trans (mul_le_mul ab1 (pow_le_pow_right₀ hm (by omega)) (by positivity)
        (abs_nonneg _))
    have g1 : Surds (omitted G p) (combined a b c d) :=
      (((ha.mul ho ha).add (hc.mul ho hc)).add (hb.even h hd)).add (hb.even h hd)
    have g2 : Surds (omitted G p) (combined b a d c) :=
      (((hb.even h hb).add (hd.even h hd)).add (ha.mul ho hc)).add (ha.mul ho hc)
    have m : combined a b c d ≠ combined b a d c := by
      apply sub_ne_zero.mp
      rw [paired_product]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr z)
    have r := ih t (by omega) ho le_rfl g1 g2 m (one_le_pow₀ hm) (paired_upper aa ab ac ad hxy)
    rw [paired_product,abs_mul,mul_assoc] at r
    have mm := zero_le_one.trans hm
    have t1 : |a-c-(b-d)| ≤ M := by
      rw [abs_le]
      constructor <;> linarith only [aa,ab,ac,ad,hxy]
    apply r.trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right t1 (by positivity : 0 ≤ (M^2)^(t-1))).trans ?_
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ hm (by omega)

end OPN.Chain
