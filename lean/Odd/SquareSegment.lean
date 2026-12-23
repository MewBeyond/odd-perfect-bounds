import Odd.Base

open Finset
noncomputable section
namespace OPN.Chain

def segment (f : ℕ → ℕ) (i j : ℕ) := ∏ t ∈ Ico i j, f t

lemma segment_pos {f : ℕ → ℕ} {i j : ℕ} (h : ∀ t < j, 0 < f t) :
    0 < segment f i j := prod_pos fun _ ht => h _ (mem_Ico.mp ht).2

end OPN.Chain
