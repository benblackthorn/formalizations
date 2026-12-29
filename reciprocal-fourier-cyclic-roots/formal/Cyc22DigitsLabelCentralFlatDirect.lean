module

import Cyc22CapComplete
public import Cyc22DigitsLabelCentralFlatFold
public import Cyc22DigitsLabelCentralFlatMass
public import Cyc22DigitsLabelCentralRoot

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- A strict inequality is essential. These are oriented
marginals and the separately counted joint mass. -/
abbrev FrontHistogram (q : C22ProjectiveRoot) : Prop :=
  ∀ f : ℕ × ℕ → ℤ, directedRead q f =
    4404400 * f (0,0) + 1045440 * f (1,0) +
    1277760 * f (0,1) + 2265120 * f (2,1)

/-- Cardinality requirement of 1984400 joint masks on the front. -/
abbrev FrontJoint (q : C22ProjectiveRoot) : Prop :=
  (jointIn q (front q)).card = 1984400

theorem mirror_front {q : C22ProjectiveRoot} (h : FrontHistogram q) :
    CentralMirror q := by
  refine ⟨C22Digits.Center.cap q,(0,0),(0,0),by decide,by decide,by decide,by decide,?_⟩
  intro f
  rw [line_read,h f,h (fun b => f b.swap),mirrorBase]
  change 4404400 * f (0,0) + 1045440 * f (1,0) + 1277760 * f (0,1) +
    2265120 * f (2,1) +
      (4404400 * f (0,0) + 1045440 * f (0,1) + 1277760 * f (1,0) +
        2265120 * f (1,2)) = _
  omega

theorem jointIn_all (q : C22ProjectiveRoot) :
    jointIn q (lineMasks q) = jointSquares q := by
  apply Finset.ext
  intro p
  rw [jointIn_mem,joint_mem]
  exact ⟨fun h => h.2,fun h => ⟨line_mem.mpr ⟨h.1.1,h.1.2.1⟩,h⟩⟩

theorem canonical_twice {q : C22ProjectiveRoot}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q) :
    (c22ActualCanonicalDenseBalancedLabels q).card =
      2 * (jointIn q (front q)).card := by
  rw [canonical_card hc hd,← jointIn_all,joint_fold]

theorem mass_front {q : C22ProjectiveRoot} (h : FrontHistogram q) :
    (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 ↔ FrontJoint q := by
  have hm := mirror_front h
  rw [canonical_twice hm.cap (no_diagonal hm)]
  unfold FrontJoint
  omega

/-- The two same-q numerical goals. The actual four remaining
finite inputs are explicit, with no normal or length conclusion. -/
theorem original_numerics {q : C22ProjectiveRoot}
    (ht : FrontHistogram q) (hj : FrontJoint q)
    (he : ElevenCounts q) (hb : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) ∧
      (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  ⟨euler_of_eleven (mirror_front ht) he hb,(mass_front ht).mpr hj⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
