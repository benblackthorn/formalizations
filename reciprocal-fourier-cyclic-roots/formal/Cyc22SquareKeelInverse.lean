module

public import Cyc22SquareKeelProngs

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem full_inverse {x y : FullFrame} {i j : Fin 5}
    (bit : x.1=y.1) (m : x.2.1=y.2.1)
    (safe : ratioWord i≠10)
    (e : travel (fullMap x) (prongs i)=travel (fullMap y) (prongs j)) :
    x=y := by
  have k : (travel (fullMap x) (prongs i)).erase x.2.1 =
      (travel (fullMap y) (prongs j)).erase y.2.1 := by rw [e,m]
  rw [prong_image,prong_image,m] at k
  have d : fullSpan x.2.2+y.2.1≠fullSpan x.2.2*ratioWord i+y.2.1 := by
    intro h
    have t : fullSpan x.2.2*ratioWord i=fullSpan x.2.2*1 :=
      (add_right_cancel h).symm.trans (mul_one _).symm
    exact (ratio_distinct i).2 (mul_left_cancel₀ (full_nz _) t)
  rcases unordered d k with ⟨l,_⟩|⟨l,r⟩
  · exact Prod.ext bit (Prod.ext m (full_rigid _ _ (add_right_cancel l)))
  · have t := add_right_cancel l
    rw [←add_right_cancel r, mul_assoc] at t
    exact ((ratio_no_inverse i j safe)
      (mul_left_cancel₀ (full_nz x.2.2) (t.symm.trans (mul_one _).symm))).elim

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
