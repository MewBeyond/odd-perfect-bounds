import Odd.Repetition
import Odd.Adjacent

open Finset
noncomputable section
namespace OPN.Meet

variable {n q x y : ℕ} {S : Finset ℕ}

def critical (n q : ℕ) := if q ∈ shared n then ∅ else suppliers n q

lemma critical_size (n q : ℕ) : (critical n q).card ≤ 1 := by
  unfold critical
  split
  · simp
  · exact unique_supply (by assumption)

lemma direct_row (h : y ∈ direct n q S x) : y ∈ n.primeFactors :=
  (mem_erase.mp (direct_mem h).1).2

lemma direct_value (H : opn n) (hx : x ∈ n.primeFactors) (h : y ∈ direct n q S x) :
    (row n x).factorization y = n.factorization y :=
  full_value H (mem_filter.mpr ⟨hx,(direct_mem h).2.2⟩) (direct_row h) (direct_mem h).2.1

lemma direct_divides (H : opn n) (hx : x ∈ n.primeFactors) (h : y ∈ direct n q S x) :
    powerPart n y ∣ row n x :=
  ((row_prime (direct_row h)).pow_dvd_iff_le_factorization (row_gt n x).ne').mpr
    (direct_value H hx h).ge

lemma child_lower (H : opn n) (hq : special n q) (S : Finset ℕ) (x : ℕ) :
    2 * weightOf (direct n q S x) ≤ ∑ y ∈ direct n q S x, massAt n y := by
  rw [weightOf,mul_sum]
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (L_nonneg _)
  exact_mod_cast H.many_powers hq (direct_mem hy).1

lemma child_upper (H : opn n) (hx : x ∈ n.primeFactors) (q : ℕ) (S : Finset ℕ) :
    ∑ y ∈ direct n q S x, massAt n y ≤ massAt n x + 1 := by
  calc
    _ = ∑ y ∈ direct n q S x, massAt (row n x) y := by
      apply sum_congr rfl
      intro y hy
      rw [massAt,massAt,direct_value H hx hy]
    _ ≤ L (row n x) := by
      refine sum_le_sum_of_subset_of_nonneg (fun _ hy => (direct_mem hy).2.2)
        (fun _ _ _ => mass_nn ..) |>.trans_eq (mass_all (row_gt ..))
    _ ≤ _ := by
      have hp := (row_prime hx).pos
      have g := L_le (row_gt n x) (geom_lt_twice (row_prime hx).two_le _).le
      rw [L_mul (by decide) (by positivity),L_pow] at g
      unfold massAt
      linarith only [g,L_two]

lemma ordinary_target (H : opn n) (hq : special n q) (hx : x ∈ n.primeFactors.erase q)
    (hy : y ∈ (row n x).primeFactors) : y ∈ n.primeFactors := by
  obtain ⟨hd,a⟩ := mem_erase.mp hx
  have t := (row_dvd hy).trans (row_geom_dvd a)
  rw [H.2] at t
  rcases (row_prime hy).dvd_mul.mp t with e|e
  · have he := (Nat.prime_dvd_prime_iff_eq (row_prime hy) Nat.prime_two).mp e
    have g := row_dvd hy
    rw [he] at g
    exact (hd (H.special_unique ⟨a,(geom_parity (H.row_odd a) _).mp g⟩ hq)).elim
  exact Nat.mem_primeFactors.mpr ⟨row_prime hy,e,H.1.pos.ne'⟩

lemma allocation (H : opn n) (hq : special n q) (hx : x ∈ n.primeFactors.erase q)
    (hn : x ∉ critical n q) (S : Finset ℕ) :
    leakage S x (n.factorization x) ≤ bill n S x + weightOf (direct n q S x) := by
  refine (weight_le ?_).trans (weight_union _ _)
  intro y hy
  obtain ⟨hr,hs⟩ := mem_sdiff.mp hy
  by_cases hh : y ∈ shared n
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hh,hs⟩,hr⟩)
  have neq : y ≠ q := by
    rintro rfl
    exact hn (by
      rw [critical,if_neg hh]
      exact mem_filter.mpr ⟨(mem_erase.mp hx).2,hr⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨neq,ordinary_target H hq hx hr⟩,by simp [hh,hs]⟩,hr⟩)

end OPN.Meet
