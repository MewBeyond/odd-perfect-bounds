import Odd.Overlap

open Finset
noncomputable section
namespace OPN.Meet

variable {n p x : ℕ}

lemma suppliers_subset (n p : ℕ) : suppliers n p ⊆ n.primeFactors := filter_subset ..

lemma degree_max (n p : ℕ) : (suppliers n p).card ≤ (overlap n).factorization p + 1 := by
  rcases n.primeFactors.eq_empty_or_nonempty with e|e
  · simp [suppliers,e]
  obtain ⟨x,hx,g⟩ := exists_mem_eq_sup n.primeFactors e (freq n p)
  have a := column_sum n p
  rw [g,← sum_erase_add _ _ hx] at a
  have l : ((suppliers n p).erase x).card ≤ ∑ y ∈ n.primeFactors.erase x, freq n p y := by
    have b : ((suppliers n p).erase x).card = ∑ _ ∈ (suppliers n p).erase x, 1 := by simp
    rw [b]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (erase_subset_erase x (suppliers_subset ..)))
    intro y hy
    exact row_pos (mem_filter.mp (mem_erase.mp hy).2).2
  by_cases h : x ∈ suppliers n p
  · have := card_erase_add_one h
    omega
  rw [erase_eq_of_notMem h] at l
  omega

theorem shared_iff (n p : ℕ) : p ∈ shared n ↔ 2 ≤ (suppliers n p).card := by
  constructor
  · intro hp
    by_contra! e
    rcases (suppliers n p).eq_empty_or_nonempty with a|⟨x,hx⟩
    · have z := column_sum n p
      have b : ∑ x ∈ n.primeFactors, freq n p x = 0 :=
        sum_eq_zero fun x hx => absent hx (by simp [a])
      have h : 0 < (overlap n).factorization p := row_pos hp
      omega
    exact single_out hx (by omega) hp
  intro he
  have h := degree_max n p
  exact Finsupp.mem_support_iff.mpr (by change (overlap n).factorization p ≠ 0; omega)

lemma full_value (H : opn n) (hx : x ∈ suppliers n p)
    (hp : p ∈ n.primeFactors) (h : p ∉ shared n) :
    freq n p x = n.factorization p := by
  rw [shared_iff] at h
  have eq : ∏ z ∈ n.primeFactors, row n z = 2*n := (sigma_factor H.1.pos.ne').symm.trans H.2
  have a := congrArg (fun t : ℕ => t.factorization p) eq
  have nd : ¬ p ∣ 2 := by
    intro d
    have u := (Nat.prime_dvd_prime_iff_eq (row_prime hp) Nat.prime_two).mp d
    have v := Nat.odd_iff.mp (H.row_odd hp)
    omega
  simp only [Nat.factorization_prod (fun _ _ => (row_gt n _).ne'),Finsupp.finset_sum_apply,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) H.1.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,zero_add] at a
  exact (one_owner hx (by omega)).symm.trans a

lemma unique_supply (h : p ∉ shared n) : (suppliers n p).card ≤ 1 := by
  rw [shared_iff] at h
  omega

lemma row_leaves (H : opn n) : shared n ⊆ n.primeFactors := by
  intro p hp
  have h := (row_dvd hp).trans (show overlap n ∣ 2*n by
    rw [← H.2,sigma_factor H.1.pos.ne']
    exact ⟨maxPart n n.primeFactors,by rw [mul_comm,overlap_eq];rfl⟩)
  rcases (row_prime hp).dvd_mul.mp h with t|t
  · have e := (Nat.prime_dvd_prime_iff_eq (row_prime hp) Nat.prime_two).mp t
    obtain ⟨q,hq⟩ := H.special_exists
    have l : suppliers n p ⊆ {q} := by
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      have he := row_dvd b
      rw [e] at he
      exact mem_singleton.mpr (H.special_unique ⟨a,(geom_parity (H.row_odd a) _).mp he⟩ hq)
    have k := card_le_card l
    rw [card_singleton] at k
    exact ((shared_iff n p).mp hp |>.not_gt (by omega)).elim
  exact Nat.mem_primeFactors.mpr ⟨row_prime hp,t,H.1.pos.ne'⟩

end OPN.Meet
