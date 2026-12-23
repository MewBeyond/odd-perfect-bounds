import Odd.NormGap

open Finset
noncomputable section
namespace OPN.Chain

theorem surd_drift {d m : ℕ} {G : Finset (Finset ℕ)} {A x y e : ℝ}
    (H : Classes G) (hg : G.card ≤ d) (ha : Surds G A)
    (he : 1 ≤ e) (hy : 2 ≤ y) (eq : (m:ℝ) = 2*e*y-2*x)
    (low : 0 < (m:ℝ)-A) (high : ((m:ℝ)-A)*y ≤ A) (size : 5*A ≤ 7*e) :
    y^(d+1) ≤ (8*x)^d := by
  let M := 7*e/2
  have a : 2*((m:ℝ)-A) ≤ A := by
    linarith only [high,mul_le_mul_of_nonneg_left hy low.le]
  have b : (m:ℝ)+A ≤ M := by unfold M; linarith only [size,a]
  have c : 1 ≤ M := by unfold M; linarith only [he]
  have ey : 2*e ≤ e*y := by
    linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ e by linarith only [he])]
  have t : M*y ≤ 8*x := by unfold M; linarith only [ey,a,size,eq]
  have u : 0 ≤ M := zero_le_one.trans c
  have v : 0 ≤ y := by linarith only [hy]
  have dp : 0 < d := H.pos.trans_le hg
  have gap := root_gap d H hg (Surds.nat H m) ha (sub_pos.mp low).ne' c b
  rw [abs_of_pos low] at gap
  have small : y ≤ M^d := by
    calc
      y ≤ (↑m-A)*M^(d-1)*y := le_mul_of_one_le_left v gap
      _ = ((m:ℝ)-A)*y*M^(d-1) := by ring
      _ ≤ M*M^(d-1) := mul_le_mul_of_nonneg_right
        (high.trans (by linarith only [b,Nat.cast_nonneg (α:=ℝ) m])) (by positivity)
      _ = M^d := by rw [← pow_succ',Nat.sub_add_cancel dp]
  rw [pow_succ']
  refine (mul_le_mul_of_nonneg_right small (pow_nonneg v d)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg u v) t d

end OPN.Chain
