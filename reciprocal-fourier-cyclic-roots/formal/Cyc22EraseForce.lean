module

public import Cyc22EraseResponse

public section

/- At the marked label, dΔ=R·dr. The two normalization
   coordinates are selected independently and must not vanish. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Two nonzero reference coordinates fixed in the primal and dual families. -/
structure Gauges (m : Germ R q k h w) : Prop where
  time : ∃ i : G, wave q w i ≠ 0 ∧
    m.primal i = algebraMap ℂ (Fibre m.s) (wave q w i)
  secondary : ∃ i : G, h i ≠ 0 ∧
    m.timeDual i = algebraMap ℂ (Fibre m.s) (h i)

end Cyc22.LengthInterface.Erasure.Moving
end
