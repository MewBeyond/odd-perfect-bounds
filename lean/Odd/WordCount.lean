import Odd.Cardinality

open Finset
noncomputable section
namespace OPN

lemma trim_capacity {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    (m : ℕ) (h : m ≤ ∑ i ∈ S, f i) :
    ∃ g : ι → ℕ, (∀ i, g i ≤ f i) ∧ ∑ i ∈ S, g i = m := by
  induction m with
  | zero => exact ⟨fun _ => 0,fun _ => Nat.zero_le _, by simp⟩
  | succ m ih =>
    obtain ⟨g,hg,he⟩ := ih (by omega)
    have e : ∃ j ∈ S, g j < f j := by
      by_contra! h'
      have := sum_le_sum h'
      omega
    obtain ⟨j,hj,hj'⟩ := e
    refine ⟨fun i => g i + if i=j then 1 else 0,?_,?_⟩
    · intro i
      by_cases hi : i = j
      · subst i; simpa using hj'
      · simpa [hi] using hg i
    · rw [sum_add_distrib,he]
      simp [hj]

variable {ι : Type*}

def layer (X : Finset ℕ) (v : ℕ → ι → ℕ) (i : ι) (j : ℕ) :=
  X.filter fun x => j ≤ v x i

lemma layer_mem {X : Finset ℕ} {v : ℕ → ι → ℕ} {i : ι} {j x : ℕ} :
    x ∈ layer X v i j ↔ x ∈ X ∧ j ≤ v x i := mem_filter

lemma layer_mean (X : Finset ℕ) (v : ℕ → ι → ℕ) (i : ι) (m : ℕ)
    (h : ∀ j, 0 < j → j ≤ m →
      (80/79:ℝ)^j * (layer X v i j).card < X.card) :
    (∑ x ∈ X, (min (v x i) m : ℕ)) ≤ 79 * X.card := by
  have e (x : ℕ) : (↑(min (v x i) m) : ℝ) =
      ∑ j ∈ range m, if j+1 ≤ v x i then (1:ℝ) else 0 := by
    rw [sum_boole]
    congr 1
    have g : (range m).filter (fun j => j+1 ≤ v x i) = range (min (v x i) m) := by
      ext j
      simp only [mem_filter,mem_range,lt_min_iff]
      omega
    rw [g,card_range]
  have q (j : ℕ) (hj : j ∈ range m) :
      (layer X v i (j+1)).card ≤ (X.card:ℝ) * (79/80:ℝ)^(j+1) := by
    have g := h (j+1) (by omega) (mem_range.mp hj)
    rw [show (79/80:ℝ) = (80/79)⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm]
    exact g.le
  have g := sum_le_sum q
  rw [← mul_sum] at g
  have s : ∑ j ∈ range m, (79/80:ℝ)^(j+1) ≤ 79 := by
    simp only [pow_succ,← sum_mul]
    linarith only [geom_sum_mul (79/80:ℝ) m,show (0:ℝ) ≤ (79/80:ℝ)^m by positivity]
  have e' : ∑ x ∈ X, (↑(min (v x i) m) : ℝ) = ∑ j ∈ range m, ((layer X v i (j+1)).card:ℝ) := by
    simp_rw [e]
    rw [sum_comm]
    simp only [sum_boole,layer]
  have t := g.trans (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _))
  rw [← e',mul_comm] at t
  exact_mod_cast t

variable [Fintype ι]

lemma large_layer (X : Finset ℕ) (v : ℕ → ι → ℕ) (m : ℕ)
    (hd : 0 < Fintype.card ι)
    (tot : ∀ x ∈ X, m + 80 * Fintype.card ι ≤ ∑ i, v x i)
    (lim : ∀ x ∈ X, ∀ i, v x i ≤ 90 * Fintype.card ι)
    (thin : ∀ i j, 0 < j → j ≤ m → (80/79:ℝ)^j * (layer X v i j).card < X.card) :
    ∃ i, X.card ≤ 90 * Fintype.card ι * (layer X v i m).card := by
  let h := Fintype.card ι
  have single (i : ι) : ∑ x ∈ X, v x i ≤
      79 * X.card + 90 * h * (layer X v i m).card := by
    refine le_trans ?_ (Nat.add_le_add_right (layer_mean X v i m (thin i)) _)
    rw [layer,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    by_cases t : m ≤ v x i
    · rw [if_pos t,mul_one]
      exact (lim x hx i).trans (Nat.le_add_left _ _)
    rw [if_neg t,mul_zero,add_zero,min_eq_left (by omega)]
  by_contra! contra
  letI : Nonempty ι := Fintype.card_pos_iff.mp hd
  have upper := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun i _ => lt_of_le_of_lt (single i) (Nat.add_lt_add_left (contra i) (79*X.card)))
  have lower := sum_le_sum tot
  rw [sum_const,card_univ,smul_eq_mul,sum_comm] at upper
  rw [sum_const,smul_eq_mul] at lower
  nlinarith only [upper,lower,Nat.zero_le (m*X.card)]

/-- A lower subvector shared by a large fraction of the rows. -/
theorem shared_word (X : Finset ℕ) (v : ℕ → ι → ℕ) (m : ℕ)
    (hd : 0 < Fintype.card ι)
    (tot : ∀ x ∈ X, m + 80 * Fintype.card ι ≤ ∑ i, v x i)
    (lim : ∀ x ∈ X, ∀ i, v x i ≤ 90 * Fintype.card ι) :
    ∃ Y ⊆ X, ∃ c : ι → ℕ, (∑ i, c i) = m ∧
      (∀ x ∈ Y, ∀ i, c i ≤ v x i) ∧
      (X.card:ℝ) ≤ 90 * Fintype.card ι * (80/79:ℝ)^m * Y.card := by
  classical
  let h := Fintype.card ι
  have hh : (1:ℝ) ≤ h := by exact_mod_cast hd
  rcases m.eq_zero_or_pos with rfl|hm
  · refine ⟨X,Subset.rfl,fun _ => 0,by simp,fun _ _ _ => Nat.zero_le _,?_⟩
    rw [pow_zero,mul_one]
    exact le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 90*h by linarith only [hh])
  by_cases g : ∃ i j, 0 < j ∧ j ≤ m ∧
      (X.card:ℝ) ≤ (80/79:ℝ)^j * (layer X v i j).card
  · obtain ⟨i,j,hj,hjm,rate⟩ := g
    let e (t : ι) := if t = i then j else 0
    have he : ∑ t, e t = j := by simp [e]
    let A := layer X v i j
    have sub : A ⊆ X := filter_subset ..
    let u := fun x t => v x t - e t
    have eq (x) (hx : x ∈ A) (t) : u x t + e t = v x t := by
      apply Nat.sub_add_cancel
      by_cases ht : t = i
      · subst t; simpa [e] using (layer_mem.mp hx).2
      simp [e,ht]
    have bound (x) (hx : x ∈ A) : m-j + 80 * Fintype.card ι ≤ ∑ t, u x t := by
      have b := tot x (sub hx)
      have g0 := sum_congr (s₁ := univ) rfl (fun t _ => eq x hx t)
      rw [sum_add_distrib,he] at g0
      change (∑ t, u x t) + j = ∑ t, v x t at g0
      omega
    obtain ⟨Y,sY,c,hc,lo,hi⟩ := shared_word A u (m-j) hd bound
      (fun x hx t => (Nat.sub_le _ _).trans (lim x (sub hx) t))
    refine ⟨Y,sY.trans sub,fun t => c t + e t,by rw [sum_add_distrib,hc,he]; omega,?_,?_⟩
    · intro x hx t
      exact (Nat.add_le_add_right (lo _ hx t) _).trans_eq (eq _ (sY hx) t)
    refine rate.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_)
    conv_rhs => rw [← Nat.sub_add_cancel hjm,pow_add]
    ring
  push Not at g
  obtain ⟨i,hi⟩ := large_layer X v m hd tot lim g
  refine ⟨_,filter_subset (fun x => m ≤ v x i) X,fun t => if t = i then m else 0,
    by simp,?_,?_⟩
  · intro x hx t
    change (if t = i then m else 0) ≤ _
    split
    · subst t; exact (mem_filter.mp hx).2
    · exact Nat.zero_le _
  have t0 : (X.card:ℝ) ≤ 90 * (Fintype.card ι:ℝ) * (layer X v i m).card := by exact_mod_cast hi
  exact t0.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) (by positivity))
termination_by m
decreasing_by omega

end OPN
