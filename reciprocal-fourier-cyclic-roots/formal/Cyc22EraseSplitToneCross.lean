module

public import Cyc22EraseSplitTonePowers

public section

/- Subtract the two corners with their original ordered holes.
   i=0 and i=k cancel before any moment hypothesis is used. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

/-- Difference of products of two power differences. -/
@[expose] def crossed (i j : ℕ) (r u s v R U S V : F) :=
  (r^i-u^i)*(s^j-v^j) - (R^i-U^i)*(S^j-V^j)

theorem det4 (P : Finset F) (a b c y z : F) :
    detMass P 4 a b c y z =
        4*mass P 1*mass P 3*block 1 3 a b c y z +
        6*mass P 2*mass P 2*block 2 2 a b c y z +
        4*mass P 3*mass P 1*block 3 1 a b c y z := by
  have compute (r u s v R U S V : F) :
      corner P 4 r u s v - corner P 4 R U S V =
        4*mass P 1*mass P 3*crossed 1 3 r u s v R U S V +
        6*mass P 2*mass P 2*crossed 2 2 r u s v R U S V +
        4*mass P 3*mass P 1*crossed 3 1 r u s v R U S V := by
    unfold corner crossed
    simp only [mass4]
    ring
  exact compute (a-y) (c-y) (b-z) (c-z) (a-z) (c-z) (b-y) (c-y)

theorem det5 (P : Finset F) (a b c y z : F) :
    detMass P 5 a b c y z =
        5*mass P 1*mass P 4*block 1 4 a b c y z +
        10*mass P 2*mass P 3*block 2 3 a b c y z +
        10*mass P 3*mass P 2*block 3 2 a b c y z +
        5*mass P 4*mass P 1*block 4 1 a b c y z := by
  have compute (r u s v R U S V : F) :
      corner P 5 r u s v - corner P 5 R U S V =
        5*mass P 1*mass P 4*crossed 1 4 r u s v R U S V +
        10*mass P 2*mass P 3*crossed 2 3 r u s v R U S V +
        10*mass P 3*mass P 2*crossed 3 2 r u s v R U S V +
        5*mass P 4*mass P 1*crossed 4 1 r u s v R U S V := by
    unfold corner crossed
    simp only [mass5]
    ring
  exact compute (a-y) (c-y) (b-z) (c-z) (a-z) (c-z) (b-y) (c-y)

theorem det6 (P : Finset F) (a b c y z : F) :
    detMass P 6 a b c y z =
        6*mass P 1*mass P 5*block 1 5 a b c y z +
        15*mass P 2*mass P 4*block 2 4 a b c y z +
        20*mass P 3*mass P 3*block 3 3 a b c y z +
        15*mass P 4*mass P 2*block 4 2 a b c y z +
        6*mass P 5*mass P 1*block 5 1 a b c y z := by
  have compute (r u s v R U S V : F) :
      corner P 6 r u s v - corner P 6 R U S V =
        6*mass P 1*mass P 5*crossed 1 5 r u s v R U S V +
        15*mass P 2*mass P 4*crossed 2 4 r u s v R U S V +
        20*mass P 3*mass P 3*crossed 3 3 r u s v R U S V +
        15*mass P 4*mass P 2*crossed 4 2 r u s v R U S V +
        6*mass P 5*mass P 1*crossed 5 1 r u s v R U S V := by
    unfold corner crossed
    simp only [mass6]
    ring
  exact compute (a-y) (c-y) (b-z) (c-z) (a-z) (c-z) (b-y) (c-y)

theorem det8 (P : Finset F) (a b c y z : F) :
    detMass P 8 a b c y z =
        8*mass P 1*mass P 7*block 1 7 a b c y z +
        28*mass P 2*mass P 6*block 2 6 a b c y z +
        56*mass P 3*mass P 5*block 3 5 a b c y z +
        70*mass P 4*mass P 4*block 4 4 a b c y z +
        56*mass P 5*mass P 3*block 5 3 a b c y z +
        28*mass P 6*mass P 2*block 6 2 a b c y z +
        8*mass P 7*mass P 1*block 7 1 a b c y z := by
  have compute (r u s v R U S V : F) :
      corner P 8 r u s v - corner P 8 R U S V =
        8*mass P 1*mass P 7*crossed 1 7 r u s v R U S V +
        28*mass P 2*mass P 6*crossed 2 6 r u s v R U S V +
        56*mass P 3*mass P 5*crossed 3 5 r u s v R U S V +
        70*mass P 4*mass P 4*crossed 4 4 r u s v R U S V +
        56*mass P 5*mass P 3*crossed 5 3 r u s v R U S V +
        28*mass P 6*mass P 2*crossed 6 2 r u s v R U S V +
        8*mass P 7*mass P 1*crossed 7 1 r u s v R U S V := by
    unfold corner crossed
    simp only [mass8]
    ring
  exact compute (a-y) (c-y) (b-z) (c-z) (a-z) (c-z) (b-y) (c-y)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
