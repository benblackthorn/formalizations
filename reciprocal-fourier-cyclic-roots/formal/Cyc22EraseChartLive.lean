module

import Cyc22LiveMove
public import Cyc22EraseChartLines

public section

/- Exactly two remaining mathematical estimates. No additional
   existential left or right witness is requested from the caller. -/
open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {c : Choice q k h w}

theorem chart_live (hq : IsPrimitiveRoot q 22)
    (p : special c →ₐ[ℂ] ℂ) (hr : p (specialize (base c) (radial c)) = 0)
    (cut : ∀ t : G → ℂ, t ≠ 0 → Law (primal q) t →
      (timeZeros (primal q t)).card ≤ 11)
    (bound : ∀ (A V : Finset G) (z : G → ℂ), A.card = 11 → V.card = 11 →
      ExactSupport z V → ExactSupport (wave q z) Aᶜ →
        dim q A V ≤ 1) :
    Live q (rowsOf q (primalAt p)) (cols q (primalAt p)) ∧
    Lines q (rowsOf q (primalAt p)) (cols q (primalAt p))
      (leftAt p) (reflected q (primalAt p)) ∧
    Moves q (rowsOf q (primalAt p)) (cols q (primalAt p)) ∧
    freqZeros (cols q (primalAt p)) = frequencyZeros (primal q (primalAt p)) := by
  obtain ⟨ta,fb,ht,hf⟩ := half_if p hr cut
  have ca : (rowsOf q (primalAt p)).card = 11 := ta
  have cv : (cols q (primalAt p)).card = 11 := reflected_card fb
  obtain ⟨rw0,rw1⟩ := right_pair hq (primalAt p)
  obtain ⟨lh0,lh1⟩ := left_pair hq p ht hf
  have line : Lines q (rowsOf q (primalAt p)) (cols q (primalAt p))
      (leftAt p) (reflected q (primalAt p)) :=
    ⟨lh0,rw0,lh1,rw1⟩
  obtain ⟨moves,lt0,read⟩ := at_boundary hq p hr
  have lt : (subFourier q (rowsOf q (primalAt p)) (cols q (primalAt p))).rank <
      (cols q (primalAt p)).card := lt0
  have dd := bound _ _ _ ca cv rw0 rw1
  have rr := read_rank q (rowsOf q (primalAt p)) (cols q (primalAt p))
  have ten : (subFourier q (rowsOf q (primalAt p)) (cols q (primalAt p))).rank = 10 := by
    rw [cv] at lt rr
    have ge : 11 ≤ (subFourier q (rowsOf q (primalAt p)) (cols q (primalAt p))).rank + 1 :=
      le_trans rr.symm.le (Nat.add_le_add_left dd _)
    exact Nat.le_antisymm (Nat.le_of_lt_succ lt) (Nat.le_of_succ_le_succ ge)
  exact ⟨⟨ca,cv,ten,leftAt p,reflected q (primalAt p),line⟩,line,moves,read⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
