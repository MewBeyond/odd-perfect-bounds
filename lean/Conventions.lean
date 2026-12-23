import Odd.Coverage
import Odd.Descartes
import Odd.Divergence
import Odd.EulerIndex
import Odd.Growth
import Odd.OddChain
import Odd.OverlapHeight
import Odd.TripleBudget

/-!
# Heights and repeated prime divisors of odd perfect numbers

Theorem 1 is unconditional. Theorem 2 and part B of Theorem 3
assume only B. Part V of Theorem 3 and Theorem 4 assume only V.
Each conditional application uses just the input indicated.
We prove neither nonexistence nor unrestricted finiteness of
odd perfect numbers.

Both inputs refer to openai/math at commit
25d68c071b4859f800ddbe07a3d51f37830104d2.
B is the following case of Theorem A, lines 120 to 137 of
preprints/The-abc-conjecture-December-11-2026/build/main.tex,
blob c6e8f56d4b1fc5666b332365ca69c2824d4130ac.
For coprime positive integers a and b with sum c, the number c
is at most the larger of K and the radical of abc raised to one
plus one billionth. Start with the product of 1000000000000000 and
1000000001. Six iterations of raising two to the current value give K.

V is the following case of Theorem A, lines 223 to 287 of
preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex,
blob 4db3eaad8ae5815550a79cc4557238422d28d919.
Use a product of a fixed positive number of projective lines over
the rationals,
with the reduced coordinate marks zero, one and infinity, the standard
integral model, only the infinite place excluded, degree bound one
and Segre heights for both bundles. For each such dimension and each
positive rational tolerance there are a nonzero rational polynomial
and a positive integer constant. For every tuple of integers at least
two off its zero set, multiply the sum of their natural logarithms by
one minus the tolerance. The result is at most the constant plus
the sum of log p over distinct primes p dividing any coordinate
or its predecessor.

The inputs below are propositions. The two equivalences give their
full arithmetic content without any reference to an odd perfect number.
The first theorem also covers formal rows with repeated labels or
composite bases. Only actual prime factorizations occur in the
subsequent height estimates for integers.
-/

open Finset
noncomputable section
set_option autoImplicit false

namespace OPN.Article

theorem read_B : BInput ↔
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a+b = c →
      (c:ℝ) ≤ max (tower 6 (10^15 * (1+10^9)))
        ((↑(∏ p ∈ (a*b*c).primeFactors, p) : ℝ)^(1+(1:ℝ)/1000000000)) :=
  ⟨fun h => h.bound, fun h => ⟨h⟩⟩

theorem read_V : VInput ↔
    ∀ (j : ℕ), 0 < j → ∀ η : ℚ, 0 < η →
      ∃ P : MvPolynomial (Fin j) ℚ, P ≠ 0 ∧ ∃ C : ℕ, 0 < C ∧
        ∀ z : Fin j → ℕ, (∀ i, 2 ≤ z i) →
          MvPolynomial.eval (fun i => (z i:ℚ)) P ≠ 0 →
          (1-(η:ℝ)) * ∑ i, Real.log (z i) ≤
            (∑ p ∈ (∏ i, z i * (z i-1)).primeFactors, Real.log p) + C := by
  constructor
  · intro v j h η e
    obtain ⟨P,hp,C,hc,g⟩ := v.bound j h η e
    refine ⟨P,hp,C,hc,?_⟩
    intro z hz ha
    have u := g z hz ha
    rw [L_rad] at u
    exact u
  intro v
  constructor
  intro j h η e
  obtain ⟨P,hp,C,hc,g⟩ := v j h η e
  refine ⟨P,hp,C,hc,?_⟩
  intro z hz ha
  rw [L_rad]
  exact g z hz ha

theorem one {ι : Type*} [Fintype ι] [DecidableEq ι] (q a : ι → ℕ) (h : ℕ)
    (h3 : ∀ i, 3 ≤ q i) (ho : ∀ i, Odd (q i)) (ha : ∀ i, 1 ≤ a i) (hh : 2 ≤ h)
    (eq : (∏ i, ∑ j ∈ range (a i + 1), q i ^ j) = h * ∏ i, q i ^ a i)
    (D : Finset ι) :
    Real.log (↑(∏ i, q i ^ a i) : ℝ) + Real.log h + 6 ≤
    ((∑ i ∈ univ \ D, Real.log (↑(q i ^ a i) : ℝ)) + Real.log h + 6) *
      ∏ i ∈ D, (4 * a i / (a i + (1:ℝ))) := by
  let R : Table ι := ⟨q,a,h,h3,ho,ha,hh,eq⟩
  have e := R.deletion D
  have hD : (univ : Finset ι) \ D = univ.filter (fun i => i ∉ D) := by ext; simp
  have ep : (∏ i ∈ D, 4 * a i / (a i + (1:ℝ))) =
      ∏ i, (if i ∈ D then 4 * a i / (a i + (1:ℝ)) else 1) := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [ep,hD,sum_filter]
  simpa only [ite_not] using e

theorem two (B : BInput) {n h : ℕ} (hn : Odd n) (hh : 2 ≤ h)
    (eq : (∑ x ∈ n.divisors, x) = h*n) :
    Real.log n ≤ 10^24 * (1 + Real.log threshold) *
      (2999/1000:ℝ)^n.primeFactors.card :=
  Table.growth_number B hn hh (by rwa [ArithmeticFunction.sigma_one_apply])

/-- The integer left after removing prime powers at S. -/
def residual (S : Finset ℕ) (m : ℕ) := ∏ p ∈ m.primeFactors \ S, p ^ m.factorization p

def values (S : Finset ℕ) := {z : ℕ | ∃ x a : ℕ, 2 ≤ x ∧ 2 ≤ a ∧
  Real.log (residual S (∑ j ∈ range (a+1), x^j)) ≤
    0.00000001 * Real.log (↑(x^a) : ℝ) ∧ z = x^(a+1)}

lemma values_eq (S : Finset ℕ) : values S = cheapPowers S := by
  ext z
  simp only [values,cheapPowers,Set.mem_setOf_eq]
  refine exists_congr fun x => exists_congr fun a => ?_
  unfold cheap
  rw [← stripped_log S (geom_pos x a)]
  rfl

theorem three_B (B : BInput) (S : Finset ℕ) :
    (values S).Finite ∧ ((values S).ncard:ℝ) ≤
      Real.exp (3 * (10^6 * (1+Real.log threshold))) + (2.9:ℝ)^S.card := by
  rw [values_eq]
  exact all_powers B S

def window (S R : Finset ℕ) (δ τ : ℝ) := {z : ℕ | 2 ≤ z ∧
  (∑ p ∈ (z * (z-1)).primeFactors \ (S ∪ R), Real.log p) ≤ (1-δ) * Real.log z ∧
  τ * (∑ p ∈ R, Real.log p) ≤ Real.log z}

lemma window_eq (S R : Finset ℕ) (δ τ : ℝ) :
    window S R δ τ = {z | inWindow S R δ τ z} := by
  ext z
  exact and_assoc.symm

theorem three_V (V : VInput) {δ τ b : ℝ} (hd : 0 < δ) (ht : 0 < τ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ S R : Finset ℕ, (window S R δ τ).Finite ∧
      ((window S R δ τ).ncard:ℝ) ≤ A * b^S.card := by
  simp_rw [window_eq]
  exact all_windows V hd ht hb

/-- Pairs with prime base. Composite bases were allowed in the count of values. -/
def residualPairs (S : Finset ℕ) := {u : ℕ × ℕ | u.1.Prime ∧ 2 ≤ u.2 ∧
    Real.log (residual S (∑ j ∈ range (u.2+1), u.1^j)) ≤
      0.00000001 * Real.log (↑(u.1^u.2) : ℝ)}

theorem prime_pairs_B (B : BInput) (S : Finset ℕ) :
    (residualPairs S).Finite ∧ ((residualPairs S).ncard:ℝ) ≤
      Real.exp (3 * (10^6 * (1+Real.log threshold))) + (2.9:ℝ)^S.card := by
  refine transfer_pairs (fun _ h => h.1) ?_ (three_B B S)
  intro u hu
  exact ⟨u.1,u.2,hu.1.two_le,hu.2.1,hu.2.2,rfl⟩

def windowPairs (S R : Finset ℕ) (δ τ : ℝ) := {u : ℕ × ℕ | u.1.Prime ∧ 1 ≤ u.2 ∧
    (∑ p ∈ (∑ j ∈ range (u.2+1), u.1^j).primeFactors \ (S ∪ R), Real.log p) ≤
      ((1-δ)*((u.2:ℝ)+1)-2)*Real.log u.1 ∧
    τ*(∑ p ∈ R, Real.log p) ≤ ((u.2:ℝ)+1)*Real.log u.1}

/-- The bound includes multiple degrees at a single prime base. -/
theorem prime_pairs_V (V : VInput) {δ τ b : ℝ} (hd : 0 < δ) (ht : 0 < τ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ S R : Finset ℕ, (windowPairs S R δ τ).Finite ∧
      ((windowPairs S R δ τ).ncard:ℝ) ≤ A*b^S.card := by
  obtain ⟨A,ha,g⟩ := all_windows V hd ht hb
  refine ⟨A,ha,fun S R => transfer_pairs (fun _ h => h.1) ?_ (g S R)⟩
  intro u hu
  refine ⟨sparse_power hu.1.two_le hu.2.2.1,?_⟩
  rw [encodePair,L_pow,Nat.cast_succ]
  exact hu.2.2.2

open Meet

def contribution (n x : ℕ) := ArithmeticFunction.sigma 1 (x^n.factorization x)

def times (n p : ℕ) :=
  (n.primeFactors.filter fun x => p ∣ contribution n x).card

def repeated (n : ℕ) := n.primeFactors.filter fun p => 2 ≤ times n p

lemma contribution_eq {n x : ℕ} (hx : x ∈ n.primeFactors) :
    contribution n x = row n x := by
  rw [contribution,ArithmeticFunction.sigma_one_apply_prime_pow (row_prime hx)]
  rfl

lemma times_eq {n p : ℕ} (hp : p.Prime) : times n p = (suppliers n p).card := by
  unfold times suppliers
  congr 1
  apply filter_congr
  intro x hx
  rw [contribution_eq hx,Nat.mem_primeFactors]
  exact ⟨fun a => ⟨hp,a,(row_gt n x).ne'⟩,fun a => a.2.1⟩

lemma repeated_eq {n : ℕ} (h : opn n) : repeated n = shared n := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,g⟩ := mem_filter.mp hp
    rw [times_eq (row_prime a)] at g
    exact (shared_iff n p).mpr g
  intro hp
  have m := row_leaves h hp
  exact mem_filter.mpr ⟨m,by rw [times_eq (row_prime m)]; exact (shared_iff n p).mp hp⟩

theorem two_suppliers {n p : ℕ} (h : opn n) :
    p ∈ repeated n ↔ p.Prime ∧ ∃ x ∈ n.primeFactors, ∃ y ∈ n.primeFactors,
      x ≠ y ∧ p ∣ contribution n x ∧ p ∣ contribution n y := by
  constructor
  · intro u
    have hp := row_prime (mem_filter.mp u).1
    have j : 1 < times n p := (mem_filter.mp u).2
    obtain ⟨x,hx,y,hy,v⟩ := one_lt_card.mp j
    exact ⟨hp,x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,v,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  rintro ⟨hp,x,hx,y,hy,v,u,d⟩
  rw [repeated_eq h,shared_iff,← times_eq hp]
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,u⟩,y,mem_filter.mpr ⟨hy,d⟩,v⟩

theorem quotient_eq {n : ℕ} (h : opn n) : overlap n =
    2*n / (n.primeFactors.fold Nat.lcm 1 (contribution n)) := by
  have e : ∏ x ∈ n.primeFactors, row n x = 2*n := (sigma_factor h.1.pos.ne').symm.trans h.2
  have g (T : Finset ℕ) (t : T ⊆ n.primeFactors) :
      T.fold Nat.lcm 1 (row n) = T.fold Nat.lcm 1 (contribution n) := by
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert i T hi ih =>
      rw [fold_insert hi,fold_insert hi,contribution_eq (t (mem_insert_self ..)),
        ih ((subset_insert ..).trans t)]
  rw [overlap,e,maxPart,g _ Subset.rfl]

def repeatedLog (n : ℕ) (S : Finset ℕ) :=
  ∑ p ∈ repeated n \ S, ((times n p:ℝ)-1) * Real.log p

lemma repeat_log_eq {n : ℕ} (H : opn n) (S : Finset ℕ) :
    repeatedLog n S = multiplicityCost n S := by
  rw [repeatedLog,repeated_eq H,multiplicityCost]
  refine sum_congr rfl fun x hx => ?_
  rw [times_eq (row_prime (row_leaves H (mem_sdiff.mp hx).1))]
  rfl

theorem four (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, Odd n → n.Perfect →
      (n.primeFactors.card:ℝ) ≤ C * b^(repeated n).card := by
  obtain ⟨C,h,a⟩ := overlap_size V hb
  refine ⟨C,h,?_⟩
  intro n hn hp
  have g := (perfect_iff _).mpr ⟨hn,hp⟩
  rw [repeated_eq g]
  exact a g

theorem four_mass (V : VInput) {D : ℝ} (h : 0 ≤ D) :
    ∃ c K : ℝ, 0 < c ∧ ∀ {n : ℕ}, Odd n → n.Perfect → K ≤ n.primeFactors.card →
      ∀ S : Finset ℕ, (S.card:ℝ) ≤ D * Real.log n.primeFactors.card →
        c * n.primeFactors.card * Real.log n.primeFactors.card ≤ repeatedLog n S ∧
        repeatedLog n S ≤ Real.log (residual S (overlap n)) := by
  obtain ⟨c,K,hc,z⟩ := log_many V h
  refine ⟨c,K,hc,?_⟩
  intro n hn hp hk S hs
  have g := (perfect_iff _).mpr ⟨hn,hp⟩
  rw [repeat_log_eq g]
  exact ⟨z g hk S hs,cost_le n S⟩

def costly (δ : ℝ) (n : ℕ) (S : Finset ℕ) :=
  n.primeFactors.filter fun x =>
    δ*((n.factorization x:ℝ)*Real.log x) <
      ∑ p ∈ (repeated n \ S).filter (fun p => p ∣ contribution n x), Real.log p

lemma costly_eq {n : ℕ} (H : opn n) (S : Finset ℕ) (δ : ℝ) :
    costly δ n S = paid δ n S := by
  rw [costly,repeated_eq H,paid]
  apply filter_congr
  intro x hx
  have f : (shared n \ S).filter (fun p => p ∣ contribution n x) =
      (shared n \ S).filter (fun p => p ∈ (row n x).primeFactors) := by
    apply filter_congr
    intro p hp
    have h := row_prime (row_leaves H (mem_sdiff.mp hp).1)
    rw [contribution_eq hx,Nat.mem_primeFactors]
    exact ⟨fun e => ⟨h,e,(row_gt n x).ne'⟩,fun e => e.2.1⟩
  rw [f]
  rfl

theorem four_general (V : VInput) {θ : ℝ} (ht : 0 < θ) (hi : θ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, 1 < b → ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, Odd n → n.Perfect →
      ∀ S : Finset ℕ,
        (n.primeFactors.card:ℝ) ≤ C*(b^S.card+(costly δ n S).card) ∧
        (Real.log n)^θ ≤ (7+C*repeatedLog n S) * (4:ℝ)^(C*b^S.card) := by
  obtain ⟨δ,hδ,u⟩ := repeated_budget V ht hi
  refine ⟨δ,hδ,?_⟩
  intro b hb
  obtain ⟨C,hc,h⟩ := u hb
  refine ⟨C,hc,?_⟩
  intro n hn hp S
  have H := (perfect_iff n).mpr ⟨hn,hp⟩
  rw [costly_eq H,repeat_log_eq H,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4),
    mul_comm (Real.log 4)]
  exact h H S

theorem four_finite (V : VInput) {D : ℝ} (hd : 0 ≤ D) :
    {n : ℕ | Odd n ∧ n.Perfect ∧
      ((repeated n).card:ℝ) ≤ D*Real.log n.primeFactors.card}.Finite := by
  apply (overlap_finite V hd).subset
  rintro n ⟨hn,hp,h⟩
  have g := (perfect_iff _).mpr ⟨hn,hp⟩
  rw [repeated_eq g] at h
  exact ⟨g,h⟩

theorem four_diffuse (V : VInput) {D β : ℝ} (hd : 0 ≤ D) (hu : 0 ≤ β) (hi : β < 1) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → Odd n → n.Perfect → ∀ S : Finset ℕ,
      (S.card:ℝ) ≤ D*Real.log (Real.log (Real.log n)) → (Real.log n)^β < repeatedLog n S := by
  obtain ⟨B,hB⟩ := (diffuse V hd hu hi).bddAbove
  refine ⟨B+1,?_⟩
  intro n hn ho hp S hs
  have g := (perfect_iff _).mpr ⟨ho,hp⟩
  rw [repeat_log_eq g]
  by_contra! e
  exact (Nat.not_succ_le_self B) (hn.trans (hB (show n ∈ thinCost D β from ⟨g,S,hs,e⟩)))

theorem uniform_index (B : BInput) {n p a m : ℕ} (hn : Odd n) (hp : n.Perfect)
    (pr : p.Prime) (ha : Odd a) (hm : p.Coprime m) (he : n = p^a * m^2) :
    let t := (ArithmeticFunction.sigma 1 (m^2) / p^a).primeFactors.card
    (n.primeFactors.card:ℝ) ≤ 1 + (Real.exp (3*cutoff) + (2.9:ℝ)^(1+t)) := by
  have H := (perfect_iff n).mpr ⟨hn,hp⟩
  obtain ⟨sp,e⟩ := identify_index H pr ha hm he
  have h := (effective_estimates B).euler H sp
  rw [e] at h
  exact h

theorem uniform_radical (V : VInput) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ {n q : ℕ}, Odd n → n.Perfect → q ∈ n.primeFactors →
      U ≤ Real.log n → ∀ S : Finset ℕ, S.card ≤ s →
      let i := ArithmeticFunction.sigma 1 (n / q^n.factorization q) / q^n.factorization q
      Real.log n * Real.log (Real.log n) ≤
        ε * (∑ p ∈ i.primeFactors \ S, Real.log p)^2 := by
  obtain ⟨U,h,g⟩ := index_divergence V s he
  refine ⟨U,h,?_⟩
  intro n q hn hp hq l S hs
  have a := g ((perfect_iff n).mpr ⟨hn,hp⟩) hq l S hs
  rw [← W_eq] at a
  exact a

theorem all_indices_B (B : BInput) {n q : ℕ} (hn : Odd n) (hp : n.Perfect)
    (hq : q ∈ n.primeFactors) :
    let i := ArithmeticFunction.sigma 1 (n / q^n.factorization q) / q^n.factorization q
    let H := 2 + (Real.exp (3*cutoff) + (2.9:ℝ)^(1+i.primeFactors.card))
    (n.primeFactors.card:ℝ) ≤ H ∧ (n:ℝ) ≤ Real.exp (7*(4:ℝ)^H) := by
  have h := (perfect_iff n).mpr ⟨hn,hp⟩
  have u := (effective_estimates B).index h hq
  refine ⟨u,?_⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4),mul_comm (Real.log 4)]
  exact h.of_k_bound u

theorem all_indices_V (V : VInput) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n q : ℕ, Odd n → n.Perfect → q ∈ n.primeFactors →
      let i := ArithmeticFunction.sigma 1 (n / q^n.factorization q) / q^n.factorization q
      (n.primeFactors.card:ℝ) ≤ C*b^i.primeFactors.card := by
  obtain ⟨A,ha,h⟩ := subexp_estimates V hb
  have p := zero_lt_one.trans hb
  refine ⟨2+A*b,by positivity,?_⟩
  intro n q hn hp hq
  refine (h.index ((perfect_iff n).mpr ⟨hn,hp⟩) hq).trans ?_
  change 2+A*b^(1+omegaN (componentIndex n q)) ≤ (2+A*b)*b^omegaN (componentIndex n q)
  rw [pow_add,pow_one,add_mul,← mul_assoc A]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hb.le)) le_rfl

open scoped symmDiff

/-- The classes are represented by the sets of primes of odd valuation. -/
theorem class_block (G : Finset (Finset ℕ)) (he : ∅ ∈ G)
    (hm : ∀ u ∈ G, ∀ v ∈ G, u ∆ v ∈ G) {d : ℕ} (hd : G.card ≤ d)
    (X : ℕ → ℕ) (h : ∀ i < d, 2 ≤ X (i+1) ∧ X (i+1) < X i ∧
      (X (i+1))^2 ∣ (X i)^2 + X i + 1)
    (hg : ∀ i < d, Chain.mark (((X i)^2 + X i + 1) / (X (i+1))^2) ∈ G) :
    (X d)^(d+1) ≤ (8*X 0)^d ∧
    Real.log (X 0) < ((d:ℝ)+9)*(Real.log (X 0)-Real.log (X d)) ∧
    ∃ i < d, Real.log (X (i+1)) < (1-1/((d:ℝ)*(d+9)))*Real.log (X i) :=
  Chain.block ⟨he,fun {_ _} a b => hm _ a _ b⟩ hd
    (fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2⟩) hg

theorem slow_rows {n d : ℕ} (hn : Odd n) (hp : n.Perfect) (X : ℕ → ℕ)
    (hx : ∀ i < d, X i ∈ n.primeFactors ∧ n.factorization (X i) = 2)
    (h : ∀ i < d, 2 ≤ X (i+1) ∧ X (i+1) < X i ∧
      (X (i+1))^2 ∣ (X i)^2 + X i + 1)
    (r : ∀ i < d, (1-1/((d:ℝ)*(d+9)))*Real.log (X i) ≤ Real.log (X (i+1))) :
    d < 2^((repeated n).card+1) := by
  have H := (perfect_iff n).mpr ⟨hn,hp⟩
  rw [repeated_eq H]
  by_contra! e
  obtain ⟨_,_,i,hi,a⟩ := square_run H e hx
    (fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2⟩)
  exact a.not_ge (r i hi)

end OPN.Article
