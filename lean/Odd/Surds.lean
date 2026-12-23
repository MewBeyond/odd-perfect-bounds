import Odd.Classes
import Odd.Slope

/-! Positive sums of roots, graded by one parity at a time. -/

open Finset
open scoped symmDiff
noncomputable section
namespace OPN.Chain

inductive Surds (G : Finset (Finset ℕ)) : ℝ → Prop
  | zero : Surds G 0
  | root (n : ℕ) : 0 < n → mark n ∈ G → Surds G (Real.sqrt n)
  | add {a b : ℝ} : Surds G a → Surds G b → Surds G (a+b)

variable {G : Finset (Finset ℕ)} {x y : ℝ}

lemma Surds.nn (h : Surds G x) : 0 ≤ x := by
  induction h with
  | zero => exact le_rfl
  | root n _ _ => exact Real.sqrt_nonneg _
  | add _ _ i j => exact add_nonneg i j

lemma Surds.whole (h : Surds G x) (e : ∀ s ∈ G, ∀ p, p ∉ s) : ∃ n : ℕ, x = n := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | root n hn hu =>
    have eq : mark n = ∅ := eq_empty_iff_forall_notMem.mpr (e _ hu)
    obtain ⟨d,rfl⟩ := mark_trivial hn eq
    exact ⟨d,by rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]⟩
  | add _ _ i j =>
    obtain ⟨a,rfl⟩ := i
    obtain ⟨b,rfl⟩ := j
    exact ⟨a+b,(Nat.cast_add _ _).symm⟩

lemma Surds.nat (h : Classes G) (n : ℕ) : Surds G n := by
  rcases n.eq_zero_or_pos with e|e
  · rw [e,Nat.cast_zero]
    exact .zero
  have u := Surds.root (n^2) (by positivity) ((mark_sq n).symm ▸ h.unit)
  rwa [Nat.cast_pow,Real.sqrt_sq (by positivity)] at u

lemma Surds.product {H J : Finset (Finset ℕ)} (a : Surds G x) (b : Surds H y)
    (m : ∀ u ∈ G, ∀ v ∈ H, u ∆ v ∈ J) : Surds J (x*y) := by
  induction a with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ i j => rw [add_mul]; exact i.add j
  | root n hn hu =>
    induction b with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ i j => rw [mul_add]; exact i.add j
    | root l hl hv =>
      have c := Surds.root (n*l) (by positivity) (show mark (n*l) ∈ J from
        (mark_mul hn hl).symm ▸ m _ hu _ hv)
      rwa [Nat.cast_mul,Real.sqrt_mul (by positivity)] at c

def recorded (G : Finset (Finset ℕ)) (p : ℕ) := G.filter fun s => p ∈ s

lemma Surds.separate (a : Surds G x) (p : ℕ) :
    ∃ u v : ℝ, Surds (omitted G p) u ∧ Surds (recorded G p) v ∧ x = u+v := by
  induction a with
  | zero => exact ⟨0,0,.zero,.zero,(zero_add 0).symm⟩
  | root n hn hu =>
    by_cases k : p ∈ mark n
    · exact ⟨_,_,.zero,.root _ hn (mem_filter.mpr ⟨hu,k⟩),(zero_add _).symm⟩
    exact ⟨_,_,.root _ hn (mem_filter.mpr ⟨hu,k⟩),.zero,(add_zero _).symm⟩
  | add _ _ i j =>
    obtain ⟨a,b,ha,hb,rfl⟩ := i
    obtain ⟨c,d,hc,hd,rfl⟩ := j
    exact ⟨_,_,ha.add hc,hb.add hd,add_add_add_comm _ _ _ _⟩

lemma Surds.mul (h : Classes G) (a : Surds G x) (b : Surds G y) : Surds G (x*y) :=
  a.product b fun _ hu _ hv => h.mul hu hv

lemma Surds.even {p : ℕ} (h : Classes G) (a : Surds (recorded G p) x)
    (b : Surds (recorded G p) y) : Surds (omitted G p) (x*y) := by
  refine a.product b ?_
  intro r hr s hs
  obtain ⟨ar,br⟩ := mem_filter.mp hr
  obtain ⟨as',bs⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h.mul ar as',by simp [mem_symmDiff,br,bs]⟩

end OPN.Chain
