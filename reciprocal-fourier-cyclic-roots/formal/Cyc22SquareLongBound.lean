module

public import Cyc22SquareLayerBound

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

theorem minority_submatrix {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X Y M N : Finset Key}
    (lo : presents U l X Y) (hi : presents V f M N)
    (long : X.card≤(M∪N).card) (short : (M∩N).card≤Y.card) :
    X.card+(M∩N).card ≤ (block q U V).rank := by
  obtain ⟨R,a⟩ := Finset.powersetCard_nonempty.mpr short
  obtain ⟨sub,c⟩ := Finset.mem_powersetCard.mp a
  have keep : Over.form l X R ⊆ U := restrict_layers lo (by exact fun _ h => h) sub
  have r := rank_of_dead hq (Over.recorded l X R) hi
    (fun _ _ law => shared_tests hq law long c.le)
  have h := Over.smaller_rows (V:=V) q keep
  rw [r,Over.card_form,c] at h
  exact h

end Singleton

end Regular

end Grading

end Cyc22.Rect
