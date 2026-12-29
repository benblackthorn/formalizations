module

public import RFT31PointScalar
import RFT31FifthFrame

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F : Presentation} {t : ℂ} {b : Bool}

theorem oneRow (hF : short F) (g : Frame) (hu : ‖t‖ = 1)
    (hx : ∀ j, IsOfFinOrder (view g (F t) b j)) :
    ∃ s : ℂ, IsOfFinOrder s ∧ view g (F t) b = view g (F s) b := by
  by_cases ht : IsOfFinOrder t
  · exact ⟨t,ht,rfl⟩
  refine ⟨1,IsOfFinOrder.one,?_⟩
  funext j
  exact nonperiodic (viewed hF g b j) hu ht (hx j) t hu

theorem bothRows (hF : short F) (g : Frame) (hu : ‖t‖ = 1)
    (hx : torsionPair (view g (F t))) :
    ∃ s : ℂ, IsOfFinOrder s ∧ view g (F t) = view g (F s) := by
  by_cases ht : IsOfFinOrder t
  · exact ⟨t,ht,rfl⟩
  refine ⟨1,IsOfFinOrder.one,?_⟩
  funext b j
  exact nonperiodic (viewed hF g b j) hu ht (hx b j) t hu

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint
