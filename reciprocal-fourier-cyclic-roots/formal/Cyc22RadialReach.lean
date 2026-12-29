module

public import Cyc22RadialCarry

public section

/- Recover original z on both sides. Only vanishing, not equality of
   the values, is transported through the primitive power change. -/
namespace Cyc22.LengthInterface.Boundary.Flux.Shore
open Gate

variable {q z : ℂ} {A V : Finset G} {a b : Step} {r c : Vec}

theorem rephase (hq : IsPrimitiveRoot q 22) (hz : IsPrimitiveRoot z 22)
    (f : Law q z a b r c) (source : Live q A V) (target : Live z (move a A) (move b V)) :
    Radial q A V ↔ Radial z (move a A) (move b V) := by
  obtain ⟨h,w,s⟩ := source.2.2.2
  obtain ⟨x,t⟩ := direction hq source s
  have p := (path_iff hq h x A V).mp t
  rw [one_test hq source s p,one_test hz target (lines f s) (directions f p),counts f s]

end Cyc22.LengthInterface.Boundary.Flux.Shore
