module

public import Cyc22SquareKeelSpout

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

set_option maxRecDepth 4096 in
theorem arisen {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    sands∪ponds ⊆ tier q 7 5 := by
  intro p h
  rcases Finset.mem_union.mp h with s|t
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp s
    exact print_yes hq x.1 x.2.1.1 (halfMap x.2.1)
      (dry_ok x.2.2) (dry_exact x.2.2)
  · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp t
    exact print_yes hq y.1 y.2.1.1 (fullMap y.2.1)
      (wet_ok y.2.2) (wet_exact y.2.2)

theorem sands_size : sands.card=1016400 := by
  rw [sands,Finset.card_image_of_injective _ traceDry_injective,Finset.card_univ]
  simp only [Sill,HalfFrame,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card Key=11 by decide,show Fintype.card Bool=2 by decide]

theorem ponds_size : ponds.card=726000 := by
  rw [ponds,Finset.card_image_of_injective _ traceWet_injective,Finset.card_univ]
  simp only [Spout,HalfFrame,FullFrame,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card Key=11 by decide,show Fintype.card Bool=2 by decide]

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
