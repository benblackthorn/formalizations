module

public import Cyc22SquareParadeSeries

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

namespace Panel.Parade

open Beacon

/-- Sum of the weights of keys whose parity label has the selected grid address. -/
@[expose] noncomputable def draw (l : Bool) (X : Finset Key) (u : Key → ℂ) (i : Site) :=
  ∑ x∈X, if label l x=i then u x else 0

theorem draw_here {l : Bool} {X : Finset Key} (u : Key → ℂ)
    {x : Key} (k : x∈X) : draw l X u (label l x)=u x := by
  rw [draw,Finset.sum_eq_single x]
  · rw [ite_eq_left rfl]
  · intro i _ ne
    exact ite_eq_right fun e => ne (Over.one_label l e)
  · exact fun h => (h k).elim

theorem draw_away (l : Bool) (X : Finset Key) (u : Key → ℂ) (x : Key) :
    draw l X u (label (!l) x)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (Over.not_other l i x)

theorem draw_reverse (l : Bool) (X : Finset Key) (u : Key → ℂ) (x : Key) :
    draw (!l) X u (label l x)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (Over.not_other l x i).symm

theorem site_sum (U : Shore) (g : Site → ℂ) :
    (∑ i : ↥U,g i.val)=∑ i∈U,g i := by
  change (∑ i∈U.attach,g i.val)=_
  rw [Finset.sum_attach]

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
