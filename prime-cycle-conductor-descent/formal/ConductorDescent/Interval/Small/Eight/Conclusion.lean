module

public import ConductorDescent.Interval.Small.Eight.Parts
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.Eight

/-!
# Conductor descent on every group of order eight
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem at_eight (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8) :
    (legendrePairs k G).Nonempty → Assembly.Result k 3 G := by
  refine Assembly.build ho least (by omega) ?_ ?_
  · rintro ⟨A,B⟩ pair
    obtain ⟨a,ha,b,hb,good,l,r⟩ := signed_pair ho pair
      (nonzero_through_eight ho least size.le pair)
      (nonzero_through_eight ho least size.le (swap_pair pair))
    have eq := signed ho least size good l r
    exact ⟨a,ha,b,hb,good,eq.1,eq.2.1⟩
  rintro ⟨A,B⟩ norm
  exact local_eight ho least size norm

end ConductorDescent.Interval.Small.EightSites
