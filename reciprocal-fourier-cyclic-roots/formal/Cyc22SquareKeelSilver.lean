module

public import Cyc22SquareKeelCurrency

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

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem issue_positive {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (x : HalfFrame) (b : Bool) (g : Code) {a : Head} {Z : FourSet}
    (h : sortedData a Z) (ok : complete a.profile Z=true) :
    issue x b g a Z∈tier q 7 6 := by
  rw [read_issue q x b g h,front,rear,bed_rank hq]
  obtain ⟨m,n⟩ := asc_keys h.2
  exact positive_at (twist_primitive hq _ _) (bed_read _ _ _) (bed_read _ _ _) h.1.2 m n ok

theorem rear_identity {a c : Head} {b d : Bool} {g h : Code}
    (u : a.ok) (v : c.ok) (e : rear b g a=rear d h c) :
    b=d ∧ travel g a.profile.M=travel h c.profile.M ∧
      travel g a.profile.N=travel h c.profile.N := by
  have r (A : Head) (k : A.ok) (s : Code) :
      (travel s A.profile.N).card<(travel s A.profile.M).card := by
    rw [moved_card,moved_card,(head_size k).1,(head_size k).2.1]; decide
  exact bed_inverse (r a u g) (r c v h) e

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
