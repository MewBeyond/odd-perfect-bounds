import Odd.Log

open Finset
noncomputable section
namespace OPN

structure Forest where
  nodes : Finset ℕ
  kids : ℕ → Finset ℕ
  inside : ∀ x ∈ nodes, kids x ⊆ nodes
  lower : ∀ {x y}, y ∈ kids x → y < x
  unique : ∀ x ∈ nodes, ∀ z ∈ nodes, ∀ y ∈ kids x, y ∈ kids z → x = z

namespace Forest

variable (T : Forest)

lemma aggregate {v : ℕ → ℝ} (hv : ∀ i ∈ T.nodes, 0 ≤ v i) :
    ∑ x ∈ T.nodes, ∑ y ∈ T.kids x, v y ≤ ∑ y ∈ T.nodes, v y := by
  have g : (↑T.nodes : Set ℕ).PairwiseDisjoint T.kids := by
    intro x hx z hz h
    exact disjoint_left.mpr fun {y} u r => h (T.unique x hx z hz y u r)
  rw [← sum_biUnion g]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => hv y hy)
  intro y hy
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
  exact T.inside x hx h

lemma contract {ρ : ℝ} (hr : 0 ≤ ρ) {v : ℕ → ℝ} (hv : ∀ i ∈ T.nodes, 0 ≤ v i)
    (Y : Finset ℕ) (hy : Y ⊆ T.nodes)
    (h : ∀ x ∈ T.nodes, x ∉ Y → v x ≤ ρ * ∑ y ∈ T.kids x, v y) :
    (1-ρ) * ∑ i ∈ T.nodes, v i ≤ ∑ i ∈ Y, v i := by
  have q : ∑ i ∈ T.nodes, v i ≤
      ∑ i ∈ T.nodes, ((if i ∈ Y then v i else 0) + ρ * ∑ y ∈ T.kids i, v y) := by
    apply sum_le_sum
    intro i hi
    split
    · exact le_add_of_nonneg_right (mul_nonneg hr
        (sum_nonneg fun y h => hv y (T.inside i hi h)))
    next hn => simpa only [zero_add] using h i hi hn
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hy,← mul_sum] at q
  linarith only [q,mul_le_mul_of_nonneg_left (T.aggregate hv) hr]

def approximation (G : Finset ℕ) (ρ : ℝ) (m : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 0)
    (fun _ g x => (if x ∈ G then 1 else 0) + ρ * ∑ y ∈ T.kids x, g y) m

lemma approx_step (G : Finset ℕ) (ρ : ℝ) (m x : ℕ) :
    T.approximation G ρ (m+1) x =
    (if x ∈ G then 1 else 0) + ρ * ∑ y ∈ T.kids x, T.approximation G ρ m y := rfl

def influence (G : Finset ℕ) (ρ : ℝ) (x : ℕ) := T.approximation G ρ (x+1) x

lemma stable (G : Finset ℕ) (ρ : ℝ) (n : ℕ) :
    ∀ x m : ℕ, x < n → x < m → T.approximation G ρ n x = T.approximation G ρ m x := by
  induction n with
  | zero => intro x m; omega
  | succ n ih =>
    intro x m hn hm
    cases m with
    | zero => omega
    | succ m =>
      rw [approx_step,approx_step]
      congr 2
      refine sum_congr rfl fun y hy => ?_
      have := T.lower hy
      exact ih y m (by omega) (by omega)

lemma influence_eq (G : Finset ℕ) (ρ : ℝ) (x : ℕ) :
    T.influence G ρ x = (if x ∈ G then 1 else 0) + ρ * ∑ y ∈ T.kids x, T.influence G ρ y := by
  unfold influence
  rw [approx_step]
  congr 2
  exact sum_congr rfl fun y hy => T.stable G ρ x y (y+1) (T.lower hy) (by omega)

end Forest

end OPN
