import Odd.EffectiveCount
import Odd.Leakage

open Finset
noncomputable section
namespace OPN

lemma every_subset {α : Type*} (X : Set α) {c : ℝ}
    (h : ∀ Y : Finset α, (↑Y : Set α) ⊆ X → (Y.card:ℝ) ≤ c) :
    X.Finite ∧ (X.ncard:ℝ) ≤ c := by
  classical
  have f : X.Finite := by
    by_contra hinf
    obtain ⟨m,he⟩ := exists_nat_gt c
    obtain ⟨Y,hy,hc⟩ := Set.Infinite.exists_subset_card_eq hinf m
    exact he.not_ge (hc ▸ h Y hy)
  refine ⟨f,?_⟩
  rw [Set.ncard_eq_toFinset_card X f]
  exact h _ f.coe_toFinset.subset

/-- Count power values once, irrespective of the number of representations. -/
def cheapPowers (S : Finset ℕ) : Set ℕ :=
  {z | ∃ x a : ℕ, 2 ≤ x ∧ 2 ≤ a ∧ cheap S x a ∧ z = x^(a+1)}

theorem all_powers (B : BInput) (S : Finset ℕ) :
    (cheapPowers S).Finite ∧ ((cheapPowers S).ncard:ℝ) ≤ effectiveCount S.card := by
  apply every_subset
  intro Z h
  have ex : ∀ z ∈ Z, ∃ x a : ℕ, 2 ≤ x ∧ 2 ≤ a ∧ cheap S x a ∧ z = x^(a+1) :=
    fun _ hz => h hz
  choose! u f hu hf hc he using ex
  exact count_values B (S := S) (u := u) (f := f)
    (fun x hx y hy e => (he x hx).trans (e.trans (he y hy).symm))
    (fun z hz => ⟨hu _ hz,hf _ hz,hc _ hz⟩)

theorem all_sparse (V : VInput) {δ b : ℝ} (hd : 0 < δ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ S : Finset ℕ, {z | sparse S δ z}.Finite ∧
      ({z | sparse S δ z}.ncard:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,ha,g⟩ := count_outside V hd hb
  exact ⟨A,ha,fun S => every_subset _ (fun Y hy => g S Y fun _ hz => hy hz)⟩

def signatures (S : Finset ℕ) :=
  {u : ℕ × ℕ | u.1.Prime ∧ 2 ≤ u.2 ∧ (geom u.1 u.2).primeFactors ⊆ S}

def encodePair (u : ℕ × ℕ) := u.1^(u.2+1)

lemma prime_pairs_inj {A : Set (ℕ × ℕ)} (pr : ∀ u ∈ A, u.1.Prime) :
    Set.InjOn encodePair A := by
  intro u hu v hv h
  unfold encodePair at h
  have h1 := prime_eq_of_pow (pr u hu) (pr v hv) (Nat.succ_pos _) h
  rw [← h1] at h
  exact Prod.ext h1 (Nat.succ.inj ((pow_right_strictMono₀ (pr u hu).one_lt).injective h))

lemma signatures_subset (S : Finset ℕ) : Set.MapsTo encodePair (signatures S) (cheapPowers S) := by
  intro u hu
  refine ⟨u.1,u.2,hu.1.two_le,hu.2.1,?_,rfl⟩
  rw [cheap,off_zero (geom_pos _ _) hu.2.2]
  exact mul_nonneg (by norm_num) (L_nonneg _)

lemma transfer_pairs {A : Set (ℕ × ℕ)} {X : Set ℕ} {c : ℝ}
    (pr : ∀ u ∈ A, u.1.Prime) (hf : Set.MapsTo encodePair A X)
    (h : X.Finite ∧ (X.ncard:ℝ) ≤ c) :
    A.Finite ∧ (A.ncard:ℝ) ≤ c := by
  apply every_subset
  intro Y hy
  rw [← card_image_of_injOn ((prime_pairs_inj pr).mono hy)]
  refine le_trans (Nat.cast_le.mpr ?_) h.2
  rw [Set.ncard_eq_toFinset_card _ h.1]
  apply card_le_card
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact h.1.mem_toFinset.mpr (hf (hy hu))

theorem effective_signatures (B : BInput) (S : Finset ℕ) :
    (signatures S).Finite ∧ ((signatures S).ncard:ℝ) ≤ effectiveCount S.card :=
  transfer_pairs (fun _ hu => hu.1) (signatures_subset S) (all_powers B S)

theorem subexp_signatures (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ S : Finset ℕ, (signatures S).Finite ∧
      ((signatures S).ncard:ℝ) ≤ A * b^S.card := by
  obtain ⟨A,ha,g⟩ := all_sparse V (by norm_num : 0 < (1:ℝ)/3) hb
  exact ⟨A,ha,fun S => transfer_pairs (fun _ hu => hu.1)
    (fun _ hu => sparse_full hu.1.two_le hu.2.1 hu.2.2) (g S)⟩

end OPN
