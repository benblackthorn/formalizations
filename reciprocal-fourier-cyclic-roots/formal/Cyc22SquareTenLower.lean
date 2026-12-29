module

public import Cyc22SquareTenGrid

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

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

/-- Set of all width-ten cells produced by the chosen branch. -/
@[expose] noncomputable def population (t : Bool) : Finset Cell := Finset.univ.image (write t)

theorem pop_card (t : Bool) : (population t).card = if t then 4840 else 2420 := by
  rw [population,Finset.card_image_of_injective _ (unique t),Finset.card_univ,grid_size]

theorem chart_mem (t r k : Bool) (w : Frame.MapKey) (u : Frame.K) :
    chart t r k w u ∈ population t :=
  Finset.mem_image.mpr ⟨_,Finset.mem_univ _,write_normal t r k w u⟩

variable {q : ℂ}

theorem displayed (hq : IsPrimitiveRoot q 22) (t : Bool) :
    population t ⊆ bucket q (minor t) 5 0 := by
  intro p h
  obtain ⟨⟨r,k,u,a,i⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact accepted hq t r k (axis t a i) u

theorem separate (hq : IsPrimitiveRoot q 22) :
    Disjoint (population false) (population true) := by
  apply Finset.disjoint_left.mpr
  intro p a b
  have h := ((bucket_iff _ _ _ _ p).mp (displayed hq false a)).2.2.1
  have g := ((bucket_iff _ _ _ _ p).mp (displayed hq true b)).2.2.1
  exact (by decide : minor false ≠ minor true) (h.symm.trans g)

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
