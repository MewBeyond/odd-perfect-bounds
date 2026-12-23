import Odd.Window
import Odd.Gather
import Odd.Receivers

open Finset
noncomputable section
namespace OPN

theorem moderate_count_rows (V : VInput) {τ b : ℝ} (ht : 0 < τ) (hb : 1 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n q : ℕ}, opn n → q ∈ n.primeFactors → ∀ S : Finset ℕ,
      ((heavy n q S (τ*W n q S)).card:ℝ) ≤ 1 + A*b^(S.card+1) := by
  obtain ⟨A,ha,g⟩ := window_rows V ht hb
  refine ⟨A,ha,?_⟩
  intro n q H hq S
  obtain ⟨p,hp⟩ := H.special_exists
  let X := heavy n q S (τ*W n q S)
  have hm : X ⊆ n.primeFactors.erase q :=
    fun _ hx => H.heavy_mem hq (mul_nonneg ht.le (W_nonneg ..)) hx
  have a := remaining_covered hq ((erase_subset p X).trans hm) (fun x hx =>
    H.many_powers hp (mem_erase.mpr ⟨(mem_erase.mp hx).1,
      (mem_erase.mp (hm (mem_erase.mp hx).2)).2⟩))
  rw [H.index_support hq] at a
  have h : insert q (componentIndex n q).primeFactors ⊆ insert q S ∪ receivers n q S := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact mem_union_left _ (mem_insert_self ..)
    by_cases z : x ∈ S
    · exact mem_union_left _ (mem_insert_of_mem z)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,z⟩)
  have bnd := g (insert q S) (receivers n q S) (X.erase p) n.factorization
    (fun x hx => ⟨(a x hx).1,(a x hx).2.1,((a x hx).2.2).trans h⟩)
    (fun _ hx => (mem_filter.mp (mem_erase.mp hx).2).2.le)
  have l : (X.card:ℝ) ≤ 1 + (X.erase p).card := by
    have : X.card ≤ 1 + (X.erase p).card := by
      rw [card_erase_eq_ite]
      split <;> omega
    exact_mod_cast this
  exact l.trans (add_le_add le_rfl (bnd.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (card_insert_le ..)) ha.le)))

lemma opn.level_change {n q : ℕ} (H : opn n) (hq : q ∈ n.primeFactors)
    (S : Finset ℕ) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    L (peeledIndex n q (S ∪ heavy n q S r)) ≤
      (1+(receivers n q S).card*t) + (1+(heavy n q S t).card*r) := by
  let X := receivers n q (S ∪ heavy n q S r)
  let Y := receivers n q (S ∪ heavy n q S t)
  let Z := X ∩ heavy n q S t
  let i := componentIndex n q
  have u : X ⊆ Y ∪ Z := by
    intro p hp
    by_cases h : p ∈ heavy n q S t
    · exact mem_union_right _ (mem_inter.mpr ⟨hp,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, fun e => (mem_union.mp e).elim
      (fun hs => (mem_sdiff.mp hp).2 (mem_union_left _ hs)) h⟩)
  have y := H.residual_cost hq S ht
  rw [peeledIndex,stripped_log _ (H.index_pos hq),off_sum _ (H.index_pos hq)] at y ⊢
  change ∑ p ∈ X, massAt i p ≤ _
  have j : ∑ p ∈ X, massAt i p ≤ (∑ p ∈ Y, massAt i p) + ∑ p ∈ Z, massAt i p := by
    rw [← sum_union_inter]
    exact (sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => mass_nn ..)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nn ..))
  refine j.trans (add_le_add y ?_)
  have h (p) (hp : p ∈ Z) : massAt i p ≤ massAt 2 p + r := by
    obtain ⟨hx,hp'⟩ := mem_inter.mp hp
    have hl : L (powerPart n p) ≤ r := le_of_not_gt fun g =>
      (mem_sdiff.mp hx).2 (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hp').1,g⟩))
    have a := ((Nat.factorization_le_iff_dvd (H.index_pos hq).ne'
      (mul_pos (show 0 < (2:ℕ) by decide) H.1.pos).ne').mpr (H.return_dvd hq)) p
    rw [Nat.factorization_mul (by decide) H.1.pos.ne',Finsupp.add_apply] at a
    rw [powerPart,L_pow] at hl
    have g := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr a) (L_nonneg p)
    rw [Nat.cast_add,add_mul] at g
    exact g.trans (add_le_add le_rfl hl)
  have z := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_subtype Z (fun _ => Iff.rfl) (massAt 2)] at z
  have a := mass_sparse (by decide : 0 < 2) (S := Z) (fun _ hx =>
    receiver_prime (mem_filter.mp (mem_inter.mp hx).2).1)
  exact z.trans (add_le_add (a.trans L_two) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (show Z ⊆ heavy n q S t from inter_subset_right))) hr))

end OPN
