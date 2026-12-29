module

public import RFT41OrdinaryAlternatingFaces

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- The universal choice is recursive in *dimension*, not in k. -/
noncomputable def tileQ (k : ℕ) : ∀ n : ℕ, cq (simplexQ.{u} n) (n + 1) := fun n =>
  match n with
  | 0 => completeQ 0 k 0 (basic 0)
  | n + 1 => completeQ (n + 1) k (n + 1)
      (basic (n + 1) + grow n (tileQ k n) (simplexQ (n + 1))
        (bd (simplexQ (n + 1)) n (basic (n + 1))))

theorem tile_read (k n : ℕ) :
    tileQ.{u} k n = completeQ n k n (before (tileQ k) (simplexQ n) n (basic n)) := by
  cases n with
  | zero => rw [before_zero, tileQ]
  | succ m => rw [before_succ, tileQ]

/-- Refinement of the basic simplex by the specified subdivision. -/
noncomputable abbrev tiled (k n : ℕ) : cq (simplexQ.{u} n) n :=
  refineOp (tileQ k) (simplexQ n) n (basic n)

theorem tiled_zero (k : ℕ) :
    tiled.{u} k 0 = act (station 0 k (k + 1)) 0 (basic 0) := by
  rw [tiled, refine_read, grow_basic, tile_read, total_zero, before_zero]

theorem tiled_succ (k n : ℕ) :
    tiled.{u} k (n + 1) =
      act (station (n + 1) k (k + 1)) (n + 1)
        (before (tileQ k) (simplexQ (n + 1)) (n + 1) (basic (n + 1))) -
      completeQ (n + 1) k n (refineOp (tileQ k) (simplexQ (n + 1)) n
        (bd (simplexQ (n + 1)) n (basic (n + 1)))) := by
  rw [tiled, refine_read, grow_basic, tile_read, total_succ, bd_before]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
