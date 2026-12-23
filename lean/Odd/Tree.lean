import Odd.Active

open Finset
noncomputable section
namespace OPN.Meet

variable {θ : ℝ} {n q : ℕ} (H : opn n) (hq : special n q)
variable (D : Rate θ) (S : Finset ℕ)

def outgoing (δ : ℝ) (n q : ℕ) (S : Finset ℕ) (x : ℕ) :=
  if x ∈ active δ n q S then direct n q S x else ∅

lemma outgoing_mem {δ : ℝ} {S : Finset ℕ} {x y : ℕ} (hy : y ∈ outgoing δ n q S x) :
    x ∈ active δ n q S ∧ y ∈ direct n q S x := by
  unfold outgoing at hy
  split at hy
  · exact ⟨by assumption,hy⟩
  · simp at hy

include H hq

def tree : Forest where
  nodes := n.primeFactors
  kids := outgoing D.loss n q S
  inside := fun _ _ _ hy => direct_row (outgoing_mem hy).2
  lower := fun hy => (falling H hq (outgoing_mem hy).1 (outgoing_mem hy).2).1
  unique := fun _ hx _ hz _ hy hw => direct_unique hx hz (outgoing_mem hy).2 (outgoing_mem hw).2

lemma moving {x : ℕ} (hx : x ∈ n.primeFactors)
    (hn : x ∉ stops D.loss n q S) (he : x ∉ paid D.loss n S) :
    D.factor (active D.loss n q S) x * (massAt n x)^θ ≤
      D.ρ * ∑ y ∈ (tree H hq D S).kids x,
        D.factor (active D.loss n q S) y * (massAt n y)^θ := by
  have hx' : x ∈ active D.loss n q S := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hn⟩,he⟩
  simpa only [tree,outgoing,if_pos hx'] using send H hq hx'

lemma monotone {x y : ℕ} (hy : y ∈ (tree H hq D S).kids x) :
    (massAt n y)^θ ≤ (massAt n x)^θ :=
  Real.rpow_le_rpow (mass_nn ..)
    (falling H hq (outgoing_mem hy).1 (outgoing_mem hy).2).2.2 D.lo.le

lemma node_bound :
    (omegaN n:ℝ) ≤ Forest.toll D.ρ D.minimum *
        (((stops D.loss n q S).card:ℝ) + (paid D.loss n S).card) := by
  exact (tree H hq D S).count_nodes (v := fun x => (massAt n x)^θ)
    (f := D.factor (active D.loss n q S)) D.pos.le D.lt D.min_pos
    (paid_subset ..) (fun _ _ => D.bounds _ _)
    (fun _ hx => Real.rpow_pos_of_pos (zero_lt_one.trans_le (base_mass H hx)) _)
    (fun _ _ _ hy => monotone H hq D S hy) (fun _ => moving H hq D S)

def protectedSet := (tree H hq D S).zone (stops D.loss n q S) D.ρ D.minimum

lemma protected_size :
    ((protectedSet H hq D S).card:ℝ) ≤ Forest.toll D.ρ D.minimum * (stops D.loss n q S).card :=
  (tree H hq D S).zone_bound _ D.pos.le D.lt D.min_pos

lemma protected_rest :
    ∑ x ∈ n.primeFactors \ protectedSet H hq D S, (massAt n x)^θ ≤
      Forest.toll D.ρ D.minimum * ∑ x ∈ paid D.loss n S, (massAt n x)^θ :=
  (tree H hq D S).discounted (v := fun x => (massAt n x)^θ)
    (f := D.factor (active D.loss n q S)) D.pos.le D.lt D.min_pos
    (paid_subset ..) (fun _ _ => D.bounds _ _) (fun _ _ => Real.rpow_nonneg (mass_nn ..) _)
    (fun _ _ _ hy => monotone H hq D S hy) (fun _ => moving H hq D S)

end OPN.Meet
