module

public import BHP8PeakBlocks
public import BHP8PeakAngles

public section

/- Pointwise readback before integrating. A single four-valued label
   controls both the second block and the remaining 18 coordinates. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Butson.EightMoment.Rotation (Input Mat U)
open BHP8.Peak (cap pair other opposite second)

private theorem four_cases : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide

theorem circle_algebra (z : Circle) (k : Fin 4) :
    (3 * (turn (z : ℂ)).trace + 3 * parity k * (turn (quarter k)).trace + residual k) / 36 =
      circleKernel k (circleCoord z) := by
  rw [turn_trace, turn_trace]
  rcases four_cases k with rfl | rfl | rfl | rfl <;>
    norm_num [quarter, parity, residual, circleKernel, circleCoord, cap, other] <;> ring

theorem spin_algebra (x y : SO3) (k : Fin 4) :
    (3 * x.val.trace + 3 * parity k * y.val.trace + residual k) / 36 =
      spinKernel k (spinCoord x) (spinCoord y) := by
  rcases four_cases k with rfl | rfl | rfl | rfl <;>
    norm_num [parity, residual, spinKernel, spinCoord, pair, second, opposite] <;> ring

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

theorem circle_read (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) (Z : Mat Cell) (z : Circle) (k : Fin 4)
    (u : Z * a.embed = a.embed * copies 1 (turn (z : ℂ)))
    (v : Z * b.embed = b.embed * copies (parity k) (turn (quarter k)))
    (w : Z * M = U^k.val * M) :
    Z.trace / 36 = (circleKernel k (circleCoord z) : ℂ) := by
  rw [read_three d a b Z _ _ k u v w, ← circle_algebra z k, Complex.ofReal_div]; norm_num

theorem spin_read (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) (Z : Mat Cell) (x y : SO3) (k : Fin 4)
    (u : Z * a.embed = a.embed * copies 1 x.val)
    (v : Z * b.embed = b.embed * copies (parity k) y.val)
    (w : Z * M = U^k.val * M) :
    Z.trace / 36 = (spinKernel k (spinCoord x) (spinCoord y) : ℂ) := by
  rw [read_three d a b Z _ _ k u v w, ← spin_algebra x y k, Complex.ofReal_div]; norm_num

end Butson.EightMoment.PeakBridge
end
