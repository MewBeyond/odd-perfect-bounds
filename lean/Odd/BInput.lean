import Odd.Rad

open Finset
noncomputable section
namespace OPN

def eps : ℝ := 1 / 1000000000

def tower (n : ℕ) (t : ℝ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) t (fun _ u => (2 : ℝ) ^ u) n

lemma tower_step (n : ℕ) (t : ℝ) : tower (n+1) t = (2:ℝ) ^ tower n t := rfl

def threshold : ℝ := tower 6 (10^15 * (1 + 10^9))

def budget := Real.log threshold

lemma tower_one {t : ℝ} (ht : 1 ≤ t) (n : ℕ) : 1 ≤ tower n t := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [tower_step]; exact Real.one_le_rpow (by norm_num) (zero_le_one.trans ih)

lemma threshold_one : 1 ≤ threshold := tower_one (by norm_num) _

lemma budget_nn : 0 ≤ budget := Real.log_nonneg threshold_one

/-- A single specialization of the effective abc inequality. -/
structure BInput : Prop where
  bound : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a + b = c →
    (c:ℝ) ≤ max threshold ((rad (a*b*c) : ℝ) ^ (1 + eps))

lemma BInput.primitive (B : BInput) {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (cop : a.Coprime b)
    (cov : ∀ p : ℕ, p.Prime → p ∣ b * (a+b) → p ∣ m) :
    L (a+b) ≤ budget + (1+eps) * (L a + L m) := by
  let r := rad (a*b*(a+b))
  have hd : r ∣ a*m := by
    apply rad_cover (mul_pos ha hm)
    intro p hp h
    rw [mul_assoc] at h
    exact hp.dvd_mul.mpr ((hp.dvd_mul.mp h).imp id (cov p hp))
  have hl := L_le_of_dvd (rad_pos _) (mul_pos ha hm) hd
  rw [L_mul ha hm] at hl
  have hab : 0 < a+b := by omega
  rcases le_max_iff.mp (B.bound a b _ ha hb hab cop rfl) with h|h
  · have z : L (a+b) ≤ budget := Real.log_le_log (by positivity) h
    have h0 : 0 ≤ 1 + eps := by norm_num [eps]
    exact z.trans (le_add_of_nonneg_right (mul_nonneg h0 (add_nonneg (L_nn ha) (L_nn hm))))
  · have z := Real.log_le_log (by positivity : (0:ℝ) < ↑(a+b)) h
    rw [Real.log_rpow (by exact_mod_cast rad_pos _)] at z
    change L (a+b) ≤ (1+eps) * L r at z
    exact (z.trans (mul_le_mul_of_nonneg_left hl (by norm_num [eps]))).trans
      (le_add_of_nonneg_left budget_nn)

lemma BInput.sum (B : BInput) {a b c m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a + b = c) (hm : 0 < m) (cov : ∀ p : ℕ, p.Prime → p ∣ b * c → p ∣ m) :
    L c ≤ budget + (1+eps) * (L a + L m) := by
  obtain ⟨u,v,huv,au,bv⟩ := Nat.exists_coprime a b
  have hu : 0 < u := Nat.pos_of_mul_pos_right (au ▸ ha : 0 < u * a.gcd b)
  have hv : 0 < v := Nat.pos_of_mul_pos_right (bv ▸ hb : 0 < v * a.gcd b)
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hc : c = (u+v) * a.gcd b := by rw [add_mul, ← au, ← bv, he]
  have g := B.primitive hu hv hm huv (fun p hp hd => cov p hp
    (dvd_trans hd (mul_dvd_mul (show v ∣ b from ⟨_,bv⟩) (show u + v ∣ c from ⟨_,hc⟩))))
  have loga := L_mul hu hg
  rw [← au] at loga
  rw [hc, L_mul (by omega) hg, loga]
  unfold eps at *
  linarith only [g,L_nn hg]

end OPN
