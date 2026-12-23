import Odd.Dispersion

open Finset
noncomputable section
namespace OPN

def receivers (n q : ℕ) (S : Finset ℕ) := (componentIndex n q).primeFactors \ S
def W (n q : ℕ) (S : Finset ℕ) := weightOf (receivers n q S)

def heavy (n q : ℕ) (S : Finset ℕ) (t : ℝ) :=
  (receivers n q S).filter (fun x => t < L (powerPart n x))

lemma stripped_support (S : Finset ℕ) (n : ℕ) : (stripped S n).primeFactors = n.primeFactors \ S := by
  have m (T : Finset ℕ) (sub : T ⊆ n.primeFactors) :
      (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      have h := sub (mem_insert_self p T)
      have s := (insert_subset_iff.mp sub).2
      rw [prod_insert hp,Nat.primeFactors_mul (pow_pos (row_prime h).pos (n.factorization p)).ne'
        (prod_pos (s := T) fun x hx => pow_pos (row_prime (s hx)).pos (n.factorization x)).ne',
        Nat.primeFactors_pow _ (row_pos h).ne',(row_prime h).primeFactors,ih s,singleton_union]
  exact m _ sdiff_subset

lemma W_eq (n q : ℕ) (S : Finset ℕ) :
    W n q S = L (rad (peeledIndex n q S)) := by
  rw [L_rad,peeledIndex,stripped_support]
  rfl

variable {n q x : ℕ} {S : Finset ℕ} {t : ℝ}

lemma W_nonneg (n q : ℕ) (S : Finset ℕ) : 0 ≤ W n q S := weight_nn _

lemma receiver_prime (h : x ∈ receivers n q S) : x.Prime :=
  row_prime (mem_sdiff.mp h).1

lemma receiver_le (h : x ∈ receivers n q S) : L x ≤ W n q S :=
  single_le_sum (f := L) (fun i _ => L_nonneg i) h

namespace opn

lemma heavy_mem (H : opn n) (hq : q ∈ n.primeFactors) (ht : 0 ≤ t)
    (hx : x ∈ heavy n q S t) : x ∈ n.primeFactors.erase q := by
  obtain ⟨h,e⟩ := mem_filter.mp hx
  refine mem_erase.mpr ⟨?_,Nat.mem_primeFactors.mpr ⟨receiver_prime h,?_,H.1.pos.ne'⟩⟩
  · rintro rfl
    exact H.index_avoids hq (row_dvd (mem_sdiff.mp h).1)
  · by_contra hm
    rw [powerPart,Nat.factorization_eq_zero_of_not_dvd hm,pow_zero,L_one] at e
    exact e.not_ge ht

lemma env_leak (H : opn n) (hq : q ∈ n.primeFactors)
    (S : Finset ℕ) (hx : x ∈ n.primeFactors.erase q) :
    leakage (insert q S) x (n.factorization x) ≤ W n q S := by
  have dv : geom x (n.factorization x) ∣ ArithmeticFunction.sigma 1 (rest n q) := by
    rw [← rest_sums hq]
    exact dvd_prod_of_mem _ hx
  have sub := Nat.primeFactors_mono dv (ArithmeticFunction.sigma_pos 1 _ (rest_pos hq).ne').ne'
  rw [H.index_support hq] at sub
  apply weight_le
  intro p hp
  obtain ⟨h,hs⟩ := mem_sdiff.mp hp
  have h' := sub h
  simp only [mem_insert,not_or] at hs h'
  exact mem_sdiff.mpr ⟨h'.resolve_left hs.1,hs.2⟩

lemma return_dvd (H : opn n) (hq : q ∈ n.primeFactors) : componentIndex n q ∣ 2*n := by
  have e : componentIndex n q ∣ 2 * rest n q := by
    rw [← H.returns hq]
    exact dvd_mul_right _ _
  refine e.trans (mul_dvd_mul_left _ ?_)
  exact ⟨_,(decompose hq).symm⟩

lemma residual_cost (H : opn n) (hq : q ∈ n.primeFactors) (S : Finset ℕ)
    (ht : 0 ≤ t) : L (peeledIndex n q (S ∪ heavy n q S t)) ≤
      1 + (receivers n q S).card * t := by
  let X := receivers n q (S ∪ heavy n q S t)
  have sub : X ⊆ receivers n q S := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun g =>
      (mem_sdiff.mp hx).2 (mem_union_left _ g)⟩
  have hrow (x) (hx : x ∈ X) : massAt (componentIndex n q) x ≤ massAt 2 x + t := by
    have h : L (powerPart n x) ≤ t := le_of_not_gt fun e =>
      (mem_sdiff.mp hx).2 (mem_union_right _ (mem_filter.mpr ⟨sub hx,e⟩))
    have hf := ((Nat.factorization_le_iff_dvd (H.index_pos hq).ne'
      (mul_pos (show 0 < (2:ℕ) by decide) H.1.pos).ne').mpr (H.return_dvd hq)) x
    rw [Nat.factorization_mul (by decide) H.1.pos.ne',Finsupp.add_apply] at hf
    have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hf) (L_nonneg x)
    rw [Nat.cast_add] at u
    rw [powerPart,L_pow] at h
    unfold massAt
    linarith only [h,u]
  have e := sum_le_sum hrow
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_subtype X (fun _ => Iff.rfl) (massAt 2)] at e
  have b := mass_sparse (show 0 < (2:ℕ) by decide) (S := X) (fun _ hx => receiver_prime (sub hx))
  rw [peeledIndex,stripped_log _ (H.index_pos hq),off_sum _ (H.index_pos hq)]
  exact e.trans (add_le_add (b.trans L_two)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) ht))

end opn

end OPN
