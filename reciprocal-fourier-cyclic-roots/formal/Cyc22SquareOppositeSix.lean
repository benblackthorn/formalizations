module

public import Cyc22SquareValue
public import Cyc22AdjFiveGeometry
import Cyc22GapThreeSquareGeometry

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

/-- Extract the pointwise equality from the signed transpose
on a literal singleton of the square domain. -/
theorem rank_turn (q : ℂ) (p : Cell) (same : p.1.card=p.2.card) :
    (block q p.swap.1 p.swap.2).rank=(block q p.1 p.2).rank := by
  have one : (∑ t∈({p}:Finset Cell).image Prod.swap, Orbit.signed q t)=
      ∑ t∈({p}:Finset Cell),Orbit.signed q t := by rw [transpose_sum]
  have e : Orbit.signed q p.swap=Orbit.signed q p := by simpa using one
  rw [Orbit.signed_eq q p.swap, Orbit.signed_eq q p] at e
  change (-1:ℤ)^(p.2.card+p.1.card)*
      (((min p.2.card p.1.card : ℕ):ℤ)-((block q p.2 p.1).rank:ℤ))=
    (-1:ℤ)^(p.1.card+p.2.card)*
      (((min p.1.card p.2.card : ℕ):ℤ)-((block q p.1 p.2).rank:ℤ)) at e
  rw [same,min_self,←two_mul,pow_mul] at e
  norm_num at e
  change (block q p.2 p.1).rank=(block q p.1 p.2).rank
  omega

theorem signed_loss_iff (q : ℂ) (m : ℕ) (p : Cell) :
    p∈losses q m ↔ p∈width m ∧ (block q p.1 p.2).rank<m := by
  rw [losses,Finset.mem_filter,Orbit.block_subFourier]

end Singleton

end Regular

end Grading

end Cyc22.Rect
