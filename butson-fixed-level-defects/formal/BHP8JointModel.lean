module

public import BHP8JointGlue
public import BHP8Track
public import BHP8TrackDense
public import BHP8PeakModels

import BHP8JointCopies
import BHP8JointProduct

public section

/- An actual monoid representation on the standard group, with the
   pre-existing seed projectors. Its finite part factors through C4. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation (Input Mat U)

variable {q : ℕ} [NeZero q] {K L M R W J R₂ W₂ J₂ : Mat Cell}

/-- Reduce the cyclic component of the product group modulo four. -/
@[expose] def tag (h : 4 ∣ q) (x : Space q) : Fin 4 := label h x.2.toAdd

theorem tag_one (h : 4 ∣ q) : tag h 1 = 0 := map_zero (label h)

theorem tag_mul (h : 4 ∣ q) (x y : Space q) :
    tag h (x*y) = tag h x + tag h y :=
  map_add (label h) x.2.toAdd y.2.toAdd

/-- Three copies of the first rotation without a sign change. -/
@[expose] def firstMatrix (x : Space q) : Mat TripleIndex := copies 1 x.1.1.val
/-- Three copies of the second rotation with sign determined by the finite label. -/
@[expose] def secondMatrix (h : 4 ∣ q) (x : Space q) : Mat TripleIndex :=
  copies (parity (tag h x)) x.1.2.val

omit [NeZero q] in
private theorem first_mul (x y : Space q) :
    firstMatrix (x*y) = firstMatrix x * firstMatrix y := by
  change copies 1 (x.1.1.val * y.1.1.val) = copies 1 x.1.1.val * copies 1 y.1.1.val
  simpa only [one_mul] using copies_mul 1 1 x.1.1.val y.1.1.val

private theorem second_mul (h : 4 ∣ q) (x y : Space q) :
    secondMatrix h (x*y) = secondMatrix h x * secondMatrix h y := by
  unfold secondMatrix
  rw [tag_mul, parity_add]
  exact copies_mul _ _ x.1.2.val y.1.2.val

/-- Joint representation assembled from two rotations and the finite complementary action. -/
@[expose] def rep (h : 4 ∣ q) (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) : Space q →* Mat Cell where
  toFun x := glue a b M (firstMatrix x) (secondMatrix h x) (tag h x)
  map_one' := by
    have e : firstMatrix (1 : Space q) = 1 := copies_one
    have f : secondMatrix h 1 = 1 := by
      rw [secondMatrix, tag_one, show parity 0 = 1 by simp [parity]]
      exact copies_one
    rw [e,f,tag_one,glue_one d]
  map_mul' x y := by
    rw [first_mul,second_mul,tag_mul,glue_mul d]

/-- Two-rotation model with the cyclic component reduced to four central classes. -/
@[expose] def model (h : 4 ∣ q) (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) : SpinModel h d (rep h d a b) where
  c := standard (SO3 × SO3) q
  a := a
  b := b
  first_block x := glue_first d a b (firstMatrix x) (secondMatrix h x) (tag h x)
  second_block x := glue_second d a b (firstMatrix x) (secondMatrix h x) (tag h x)
  finite x := glue_last d a b (firstMatrix x) (secondMatrix h x) (tag h x)

end Butson.EightMoment.PeakBridge.Joint
end
