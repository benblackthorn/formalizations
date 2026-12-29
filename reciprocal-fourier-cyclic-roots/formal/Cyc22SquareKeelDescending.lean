module

public import Cyc22SquareKeelFree

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {M N X Y : Finset Key} {q : ℂ}

theorem dead_if_permitted (hq : IsPrimitiveRoot q 22)
    (x : X.card≤10) (y : Y.card≤X.card) (m : M.card≤X.card)
    (hp : permits M N X.card Y.card)
    (u v : Key → ℂ) (k : ThreeLaw q M N X Y u v) :
    dead M N u v := by
  have h : Change.free (Cyc22.Rect.rows M N) (upper q X Y) :=
    Change.nonsingular (reduction hq) _ _ _ (fun i _ j => specialize_probe hq i j)
      (test_free x y m hp)
  have z := h (coeffs u v) (survey_zero k)
  constructor
  · intro a g
    exact z (false,a) (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨a,g,rfl⟩)))
  · intro a g
    exact z (true,a) (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨a,g,rfl⟩)))

theorem at_transpose (q : ℂ) (L H : Shore) :
    (block q H L).rank = (block q L H).rank := by
  have e : block q H L = (block q L H).transpose := by
    ext j i
    change q^(j.val.val*i.val.val)=q^(i.val.val*j.val.val)
    rw [Nat.mul_comm]
  rw [e,Matrix.rank_transpose]

end Keel

end Regular

end Grading

end Cyc22.Rect
