import Odd.Lengths

open Finset
noncomputable section
namespace OPN

lemma factor_of_length {r q p : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hp : p.Prime)
    (hd : p ∣ geom q (r-1)) : p ∣ r ∨ ∃ l : ℕ, l.Prime ∧ l ∣ r ∧ l ∣ p-1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hc := geom_mul q (r-1) (by omega)
  rw [Nat.sub_add_cancel hr] at hc
  have hm : (q : ZMod p)^r = 1 := by
    have e := congrArg (fun n : ℕ => (n:ZMod p)) hc
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,zero_add] at e
    exact e.symm
  have h0 : (q:ZMod p) ≠ 0 := by
    intro t
    rw [t,zero_pow (by omega : r ≠ 0)] at hm
    exact zero_ne_one hm
  let u := Units.mk0 (q:ZMod p) h0
  have ht : u ^ r = 1 := Units.ext (by simpa [u] using hm)
  have h := orderOf_dvd_of_pow_eq_one ht
  by_cases e : orderOf u = 1
  · have g : (q:ZMod p) = 1 := congrArg Units.val (orderOf_eq_one_iff.mp e)
    have hx := (ZMod.natCast_eq_natCast_iff q 1 p).mp (by simpa using g)
    have v := (geom_modeq hx (r-1)).dvd_iff (dvd_refl p)
    rw [Nat.sub_add_cancel hr] at v
    exact Or.inl (v.mp hd)
  obtain ⟨l,hl,d⟩ := Nat.exists_prime_and_dvd e
  have g := orderOf_dvd_card (x := u)
  rw [ZMod.card_units_eq_totient,Nat.totient_prime hp] at g
  exact Or.inr ⟨l,hl,d.trans h,d.trans g⟩

def selected (n : ℕ) (R : Finset ℕ) (q : ℕ) :=
  (lengths n q).filter fun d => d.primeFactors ⊆ R

def exceptions (n : ℕ) (R : Finset ℕ) :=
  n.primeFactors.filter fun p => ∃ r ∈ R, r ∣ p-1 ∧ ¬ r ∣ n.factorization p + 1

def targets (n : ℕ) (R : Finset ℕ) :=
  R ∪ exceptions n R ∪ R.biUnion (senders n)

def price (n : ℕ) (R : Finset ℕ) :=
  R.card + (exceptions n R).card + ∑ r ∈ R, n.factorization r

def volume (n : ℕ) (R : Finset ℕ) :=
  ∑ q ∈ n.primeFactors, (selected n R q).card

def missed (n : ℕ) (R : Finset ℕ) :=
  n.primeFactors.filter fun q => ¬ ∃ r ∈ R, r ∣ n.factorization q + 1

def oddPrimes (R : Finset ℕ) := ∀ r ∈ R, Nat.Prime r ∧ 3 ≤ r

variable {n p q d : ℕ} {R : Finset ℕ}

lemma volume_cover (hR : oddPrimes R) : omegaN n ≤ (missed n R).card + volume n R := by
  let X := n.primeFactors.filter (fun q => ∃ r ∈ R, r ∣ n.factorization q + 1)
  have h : X.card + (missed n R).card = omegaN n := filter_card_add_filter_neg_card_eq_card _
  have le : X.card ≤ volume n R := by
    have e : ∑ _q ∈ X, (1:ℕ) = X.card := by simp
    rw [← e]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    intro p hp
    obtain ⟨r,hr,g⟩ := (mem_filter.mp hp).2
    obtain ⟨pr,b⟩ := hR r hr
    refine card_pos.mpr ⟨r,mem_filter.mpr ⟨lengths_spec.mpr ⟨g,b⟩,?_⟩⟩
    rwa [pr.primeFactors,singleton_subset_iff]
  omega

lemma opn.target_card (H : opn n) (hR : oddPrimes R) : (targets n R).card ≤ price n R := by
  refine (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_biUnion_le.trans ?_))
  exact sum_le_sum fun r h => H.sender_count (hR r h).1 (hR r h).2

lemma opn.selected_support (H : opn n) (hq : q ∈ n.primeFactors) (hd : d ∈ selected n R q) :
    (geom q (d-1)).primeFactors ⊆ targets n R := by
  obtain ⟨h,sub⟩ := mem_filter.mp hd
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 3) (lengths_spec.mp h).2
  intro p hp
  have pp := row_prime hp
  rcases factor_of_length dp (row_prime hq).two_le pp (row_dvd hp) with a|⟨r,hr,u,e⟩
  · exact mem_union_left _ (mem_union_left _ (sub (Nat.mem_primeFactors.mpr ⟨pp,a,dp.ne'⟩)))
  have hrR := sub (Nat.mem_primeFactors.mpr ⟨hr,u,dp.ne'⟩)
  have pd := (row_dvd hp).trans ((length_divides hq h).trans (row_geom_dvd hq))
  rw [H.2] at pd
  have pn : p ∣ n := by
    rcases pp.dvd_mul.mp pd with a|a
    · rw [(Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp a] at e
      exact (hr.not_dvd_one e).elim
    exact a
  have pm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pn,H.1.pos.ne'⟩
  by_cases a : r ∣ n.factorization p + 1
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨r,hrR,mem_filter.mpr ⟨mem_filter.mpr ⟨pm,a⟩,e⟩⟩)
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨pm,r,hrR,e,a⟩))

end OPN
