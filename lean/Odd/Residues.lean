import Odd.Cardinality
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

open Finset
noncomputable section
namespace OPN

open Polynomial

lemma at_most_roots {p : ℕ} (hp : p.Prime) (a : ℕ) (Y : Finset ℕ)
    (hY : ∀ x ∈ Y, p ∣ geom x a) : (Y.image (fun x : ℕ => (x : ZMod p))).card ≤ a := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let f : Polynomial (ZMod p) := ∑ i ∈ range (a+1), X ^ i
  have val (z : ZMod p) : f.eval z = ∑ i ∈ range (a+1), z ^ i := by
    simp [f,Polynomial.eval_finset_sum]
  have h0 : f ≠ 0 := by
    intro e
    have z := val 0
    rw [e,eval_zero,sum_range_succ'] at z
    simp at z
  have hdeg : f.natDegree ≤ a := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  refine le_trans (card_le_degree_of_subset_roots (p := f) ?_) hdeg
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (show z ∈ Y.image (fun x : ℕ => (x:ZMod p)) from hz)
  rw [mem_roots h0,IsRoot,val]
  have h := (ZMod.natCast_eq_zero_iff (geom x a) p).mpr (hY x hx)
  simpa only [geom,Nat.cast_sum,Nat.cast_pow] using h

def pattern (S : Finset ℕ) (x : ℕ) : ∀ i : ↥S, ZMod i.val := fun _ => ↑x

lemma pattern_count (S Y : Finset ℕ) (a : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hY : ∀ x ∈ Y, ∀ p ∈ S, p ∣ geom x a) :
    (Y.image (pattern S)).card ≤ a ^ S.card := by
  classical
  let f := fun i : ↥S => Y.image (fun x : ℕ => (x : ZMod i.val))
  have sub : Y.image (pattern S) ⊆ Fintype.piFinset f := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  have hb (i : ↥S) (_ : i ∈ (univ : Finset ↥S)) : (f i).card ≤ a :=
    at_most_roots (hS _ i.property) a Y (fun x hx => hY x hx _ i.property)
  simpa only [prod_const,card_univ,Fintype.card_coe] using prod_le_prod' hb

lemma pattern_at {S : Finset ℕ} {x y p : ℕ} (h : pattern S x = pattern S y)
    (hp : p ∈ S) : x ≡ y [MOD p] :=
  (ZMod.natCast_eq_natCast_iff x y p).mp (congrFun h ⟨p,hp⟩)

lemma pattern_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {x y : ℕ} (h : pattern S x = pattern S y) (hxy : x < y) :
    primorial S ∣ y-x := by
  have g : S ⊆ (y-x).primeFactors := by
    intro p hp
    refine Nat.mem_primeFactors.mpr ⟨hS p hp,?_,by omega⟩
    exact (Nat.modEq_iff_dvd' hxy.le).mp (pattern_at h hp)
  exact (prod_dvd_prod_of_subset S (y-x).primeFactors (fun z => z) g).trans (rad_dvd _)

lemma small_pattern {S X : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (a : ℕ) (h : ∀ x ∈ X, x < primorial S ∧ ∀ p ∈ S, p ∣ geom x a) :
    X.card ≤ a ^ S.card := by
  have inj : Set.InjOn (pattern S) ↑X := by
    have forbid (x) (_ : x ∈ X) (y) (hy : y ∈ X)
        (he : pattern S x = pattern S y) (hxy : x < y) : False := by
      have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (pattern_dvd hS he hxy)
      have := (h y hy).1
      omega
    intro x hx y hy he
    rcases lt_trichotomy x y with g|g|g
    · exact (forbid _ hx _ hy he g).elim
    · exact g
    · exact (forbid _ hy _ hx he.symm g).elim
  have hh := pattern_count S X a hS (fun x hx => (h x hx).2)
  rwa [card_image_of_injOn inj] at hh

end OPN
