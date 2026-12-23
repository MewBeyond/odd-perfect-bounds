import Odd.Speed

/-! No lower bound on the ratios is part of the class hypothesis. -/

open Finset
noncomputable section
namespace OPN.Chain

structure Step (x y : ℕ) : Prop where
  base : 2 ≤ y
  step : y < x
  divides : y^2 ∣ F x

variable {x y d : ℕ} {X : ℕ → ℕ} {G : Finset (Finset ℕ)} {κ : ℝ}

lemma Step.one (g : Step x y) : Near 1 x y :=
  ⟨g.base,g.step,g.divides,by rw [sub_self,zero_mul]; exact L_nonneg _⟩

lemma Near.free (g : Near κ x y) : Step x y := ⟨g.base,g.step,g.divides⟩

def speed (d : ℕ) : ℝ := 1/((d:ℝ)*(d+9))

lemma speed_pos (e : 0 < d) : 0 < speed d := by unfold speed; positivity

theorem block (H : Classes G) (hd : G.card ≤ d) (g : ∀ t < d, Step (X t) (X (t+1)))
    (u : ∀ t < d, mark (jumpLabel X t) ∈ G) :
    (X d)^(d+1) ≤ (8*X 0)^d ∧
    L (X 0) < ((d:ℝ)+9)*(L (X 0)-L (X d)) ∧
    ∃ t < d, L (X (t+1)) < (1-speed d)*L (X t) := by
  have m t ht := (g t ht).one
  refine ⟨contract H hd le_rfl m u,(strong_drop H hd m u zero_le_one).1,?_⟩
  have dp := H.pos.trans_le hd
  by_contra! h
  have r (t : ℕ) (ht : t < d) : Near (speed d) (X t) (X (t+1)) :=
    ⟨(g t ht).base,(g t ht).step,(g t ht).divides,h t ht⟩
  have v := (strong_drop H hd r u (speed_pos dp).le).2
  rw [speed,one_div,mul_inv_cancel₀ (by positivity)] at v
  exact lt_irrefl _ v

lemma all_marks (B : ℕ) (a : ∀ t < d, jumpLabel X t ≤ B) :
    ∀ t < d, mark (jumpLabel X t) ∈ (Icc 1 B).powerset := by
  intro t ht
  apply mem_powerset.mpr
  intro p hp
  have r := (mem_filter.mp hp).1
  obtain ⟨h,k,l⟩ := Nat.mem_primeFactors.mp r
  exact mem_Icc.mpr ⟨h.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero l) k).trans (a t ht)⟩

end OPN.Chain
