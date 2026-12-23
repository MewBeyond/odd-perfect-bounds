import Odd.LengthLimit

open Finset
noncomputable section
namespace OPN.Chain

def runs (κ : ℝ) (x n : ℕ) :=
  ∃ X : ℕ → ℕ, X 0 = x ∧ ∀ i < n, Near κ (X i) (X (i+1))

lemma runs_nil (κ : ℝ) (x : ℕ) : runs κ x 0 := ⟨fun _ => x,rfl,by simp⟩

lemma extend {κ : ℝ} {x y n : ℕ} (h : Near κ x y) (g : runs κ y n) :
    runs κ x (n+1) := by
  obtain ⟨X,hx,u⟩ := g
  let Y : ℕ → ℕ
    | 0 => x
    | j+1 => X j
  refine ⟨Y,rfl,?_⟩
  intro j hj
  cases j with
  | zero => exact (show Near κ x (X 0) from hx.symm ▸ h)
  | succ j => exact u j (by omega)

open scoped Classical
def heights (κ : ℝ) (M x : ℕ) := (range (M+1)).filter (runs κ x)

def depth (κ : ℝ) (M x : ℕ) := (heights κ M x).sup id

lemma realizes (κ : ℝ) (M x : ℕ) : runs κ x (depth κ M x) := by
  have e : (heights κ M x).Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),runs_nil ..⟩⟩
  obtain ⟨n,h,g⟩ := exists_mem_eq_sup _ e id
  rw [depth,g]
  exact (mem_filter.mp h).2

variable {κ : ℝ} {M x y : ℕ}

lemma runs.le (h : Short κ M) {n : ℕ} (g : runs κ x n) : n ≤ M := by
  obtain ⟨X,_,e⟩ := g
  exact h X e

lemma descend (h : Short κ M) (e : Near κ x y) :
    depth κ M y + 1 ≤ depth κ M x := by
  have a := extend e (realizes κ M y)
  apply le_sup (f := id) (b := depth κ M y + 1)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (runs.le h a)),a⟩

def level (κ : ℝ) (M : ℕ) (X : Finset ℕ) (x : ℕ) :=
  if x ∈ X then depth κ M x + 1 else 0

lemma level_bound (h : Short κ M) (X : Finset ℕ) (i : ℕ) : level κ M X i ≤ M + 1 := by
  unfold level
  split
  · exact Nat.succ_le_succ (runs.le h (realizes ..))
  · omega

lemma level_step (h : Short κ M) {X : Finset ℕ} (hx : x ∈ X)
    (e : y ∈ X → Near κ x y) :
    level κ M X y + 1 ≤ level κ M X x := by
  unfold level
  rw [if_pos hx]
  by_cases hy : y ∈ X
  · rw [if_pos hy]
    exact Nat.succ_le_succ (descend h (e hy))
  rw [if_neg hy]
  omega

end OPN.Chain
