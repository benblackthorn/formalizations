module

public import Cyc22SquareUnionSix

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

variable {U V : Shore} {l f : Bool} {X Y M N : Finset Key}

theorem restrict_layers (lo : presents U l X Y)
    {R T : Finset Key} (a : R ⊆ X) (b : T ⊆ Y) : Over.form l R T ⊆ U := by
  intro i hi
  rcases Over.display (Over.recorded _ _ _) hi with ⟨x,t,rfl⟩|⟨x,t,rfl⟩
  · exact (lo.zero x).mpr (a t)
  · exact (lo.one x).mpr (b t)

theorem restrict_rank (q : ℂ) {A B : Shore} (a : A⊆U) (b : B⊆V) :
    (block q A B).rank ≤ (block q U V).rank := by
  let r : ↥A → ↥U := fun i => ⟨i.val,a i.property⟩
  let c : ↥B → ↥V := fun j => ⟨j.val,b j.property⟩
  have eq : block q A B=(block q U V).submatrix r c := by
    apply Matrix.ext
    intro i j
    rfl
  rw [eq]
  exact Matrix.rank_submatrix_le _ _ _

end Singleton

end Regular

end Grading

end Cyc22.Rect
