module

public import Cyc22SquareKeelMarked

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

set_option maxRecDepth 4096 in
theorem issued {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    sheets∪pins ⊆ tier q 7 6 := by
  intro p h
  rcases Finset.mem_union.mp h with s|t
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp s
    exact issue_positive hq x.1 x.2.1.1 (halfMap x.2.1)
      (plain_data x.2.2) (plain_exact x.2.2)
  · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp t
    exact issue_positive hq y.1 y.2.1.1 (fullMap y.2.1)
      (pinned_data y.2.2) (pinned_exact y.2.2)

theorem sheets_size : sheets.card=72600 := by
  rw [sheets,Finset.card_image_of_injective _ ink_injective,Finset.card_univ]
  simp only [Base,HalfFrame,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card Key=11 by decide,show Fintype.card Bool=2 by decide]

theorem pins_size : pins.card=363000 := by
  rw [pins,Finset.card_image_of_injective _ pin_injective,Finset.card_univ]
  simp only [Cap,HalfFrame,FullFrame,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card Key=11 by decide,show Fintype.card Bool=2 by decide]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
