module

public import Cyc22DigitsLabelCentralFlatQuadSevenDigit
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

open Unwind

variable {s t : Tile} {K L A B : Keys} {a d x w : F}

variable {Y T D J : Keys}

/-- The two components below are intentionally ordered. They
can collide on arbitrary inputs; only the recorded finite
set of tags is used for the injection. -/
abbrev glyph (K L A Y T : Keys) : ℕ :=
  100 * encode K L A + 4 * (turn Y 2 / turn T 2).val +
    (if turn Y 3 = 0 then 0 else 1) + (if mid Y = mid T then 0 else 2)

/-- Two glyphs calculated in the opposite orientations of a frame. -/
abbrev marks (Y T D J : Keys) : ℕ × ℕ :=
  (glyph (D ∩ J) (D ∪ J)ᶜ D Y T, glyph (D ∩ J) (D ∪ J)ᶜ J T Y)

theorem marks_flip (Y T D J : Keys) :
    marks T Y J D = (marks Y T D J).swap := by
  rw [marks,marks,Finset.inter_comm J D,Finset.union_comm J D]; rfl

theorem move_glyph (hk : HasSize K) (hl : HasSize L)
    (hy : HasSize Y) (ht : HasSize T) (A : Keys)
    (x w : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    glyph (changeKeys w d K) (changeKeys w d L) (changeKeys w d A)
      (changeKeys x a Y) (changeKeys x a T) = glyph K L A Y T := by
  unfold glyph
  rw [move_encode w hd hk hl,move_turn x ha hy,move_turn x ha ht,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha),move_turn x ha hy,move_mid x ha hy,
    move_mid x ha ht]
  have hz : a^3 * turn Y 3 = 0 ↔ turn Y 3 = 0 :=
    mul_eq_zero.trans (or_iff_right (pow_ne_zero 3 ha))
  have he : x+a*mid Y = x+a*mid T ↔ mid Y = mid T :=
    ⟨fun f => mul_left_cancel₀ ha (add_left_cancel f),fun f => by rw [f]⟩
  simp only [hz,he]

theorem move_marks (hk : HasSize (D ∩ J)) (hl : HasSize (D ∪ J)ᶜ)
    (hy : HasSize Y) (ht : HasSize T)
    (x w : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    marks (changeKeys x a Y) (changeKeys x a T) (changeKeys w d D) (changeKeys w d J) =
      marks Y T D J := by
  rw [marks,marks,move_inter w hd,move_rest w hd,
    move_glyph hk hl hy ht D x w ha hd,move_glyph hk hl ht hy J x w ha hd]

/-- Pair of glyphs encoding the four key sets of the tile. -/
abbrev Tile.stamp (s : Tile) := marks s.Y s.T s.D s.J

theorem Tile.flip_stamp (s : Tile) : s.flip.stamp = s.stamp.swap :=
  marks_flip _ _ _ _

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
