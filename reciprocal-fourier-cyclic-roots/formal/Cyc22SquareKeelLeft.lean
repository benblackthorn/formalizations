module

public import Cyc22SquareKeelFourTests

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

theorem left_nine {q : ℂ} {U V : Shore}
    (size : U.card=9) (bad : (block q U V).rank<9) :
    ∃ w : ↥U → ℂ,w≠0 ∧ (block q V U).mulVec w=0 := by
  have rank : (block q V U).rank=(block q U V).rank :=
    at_transpose q U V
  have dim : (block q V U).rank+
      Module.finrank ℂ (LinearMap.ker (block q V U).mulVecLin)=9 := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker]
    simp [size]
  by_contra no
  have bot : LinearMap.ker (block q V U).mulVecLin=⊥ := by
    refine le_antisymm ?_ bot_le
    intro w h
    have z : w=0 := by
      by_contra nz
      exact no ⟨w,nz,LinearMap.mem_ker.mp h⟩
    simp [z]
  rw [bot,rank] at dim
  simp at dim
  omega

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
