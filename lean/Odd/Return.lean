import Odd.Surds

/-! Initial products live in the subgroup of square classes. -/

open Finset
open scoped symmDiff
noncomputable section
namespace OPN.Chain

variable {G : Finset (Finset ℕ)} {i j n : ℕ} {f : ℕ → ℕ}

lemma Classes.stay (H : Classes G) (e : i ≤ j)
    (a : ∀ t < j, 0 < f t ∧ mark (f t) ∈ G) : mark (segment f i j) ∈ G := by
  induction j, e using Nat.le_induction with
  | base => simpa [segment,mark_one] using H.unit
  | @succ j e ih =>
    let g := fun (t : ℕ) (ht : t < j) => a t (Nat.lt.step ht)
    have pos : 0 < segment f i j := segment_pos (fun t ht => (g t ht).1)
    have u := a j (Nat.lt_succ_self _)
    have tail : segment f i (j+1) = segment f i j * f j := prod_Ico_succ_top e _
    rw [tail,mark_mul pos u.1]
    exact H.mul (ih g) u.2

lemma class_repeat {n : ℕ} (H : Classes G) (e : G.card ≤ n)
    (a : ∀ t < n, 0 < f t ∧ mark (f t) ∈ G) :
    ∃ i j d : ℕ, i < j ∧ j ≤ n ∧ segment f i j = d^2 := by
  have g (u : ℕ) (hu : u ≤ n) (t : ℕ) (ht : t < u) := a t (ht.trans_le hu)
  have m : Set.MapsTo (fun u => mark (segment f 0 u)) (range (n+1)) G := by
    intro u hu
    exact H.stay (Nat.zero_le u) (g u (Nat.le_of_lt_succ (mem_range.mp hu)))
  have c : G.card < (range (n+1)).card := by rw [card_range]; omega
  have finish (r s : ℕ) (hrs : r < s) (hs : s ≤ n)
      (he : mark (segment f 0 r) = mark (segment f 0 s)) :
      ∃ i j d : ℕ, i < j ∧ j ≤ n ∧ segment f i j = d^2 := by
    have u : 0 < segment f 0 r := segment_pos fun l hl => (a l (by omega)).1
    have v : 0 < segment f r s := segment_pos fun l hl => (a l (by omega)).1
    have h : segment f 0 r * segment f r s = segment f 0 s :=
      prod_Ico_consecutive _ (by omega) hrs.le
    rw [← h,mark_mul u v] at he
    have w : mark (segment f r s) = ∅ := by
      ext p
      have k : p ∈ mark (segment f 0 r) ↔
          p ∈ mark (segment f 0 r) ∆ mark (segment f r s) := iff_of_eq (congrArg (p ∈ ·) he)
      rw [mem_symmDiff] at k
      simp only [notMem_empty,iff_false]
      tauto
    obtain ⟨d,h0⟩ := mark_trivial v w
    exact ⟨r,s,d,hrs,hs,h0⟩
  obtain ⟨u,hu,v,hv,z,j⟩ := exists_ne_map_eq_of_card_lt_of_maps_to c m
  rw [mem_range] at hu hv
  rcases lt_or_gt_of_ne z with h|h
  · exact finish u v h (by omega) j
  exact finish v u h (by omega) j.symm

lemma offset_surds (h : Classes G) (e : i ≤ j)
    (g : ∀ t < j, 0 < f t ∧ mark (f t) ∈ G) : Surds G (offset f i j) := by
  induction j, e using Nat.le_induction with
  | base => simp only [offset,Ico_self,sum_empty]; exact .zero
  | @succ j e ih =>
    have a (t : ℕ) (ht : t < j) := g t (Nat.lt.step ht)
    rw [offset_succ f e]
    exact (ih a).add (.root _ (segment_pos fun t ht => (a t ht).1) (h.stay e a))

end OPN.Chain
