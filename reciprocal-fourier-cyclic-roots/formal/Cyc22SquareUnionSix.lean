module

public import Cyc22SquareLossSix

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

theorem loss_partition {q : ℂ} (hq : IsPrimitiveRoot q 22) (m : ℕ) :
    losses q m=positive q m ∪ (positive q m).image Prod.swap ∧
      Disjoint (positive q m) ((positive q m).image Prod.swap) := by
  constructor
  · apply Finset.ext
    intro p
    rw [loss_directions hq,Finset.mem_union,swap_mem]
  · apply Finset.disjoint_left.mpr
    intro p h t
    have g := (Finset.mem_filter.mp ((swap_mem p _).mp t)).1
    exact Finset.disjoint_left.mp (no_second_price m)
      (Finset.mem_filter.mp h).1 ((swap_mem p _).mpr g)

theorem two_cards {q : ℂ} (hq : IsPrimitiveRoot q 22) (m : ℕ) :
    (losses q m).card=2*(positive q m).card := by
  obtain ⟨a,b⟩ := loss_partition hq m
  have one : Function.Injective (Prod.swap : Cell → Cell) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    have p : (y,x)=(v,u) := e
    exact Prod.ext (congrArg Prod.snd p) (congrArg Prod.fst p)
  rw [a,Finset.card_union_of_disjoint b,Finset.card_image_of_injective _ one,two_mul]

end Singleton

end Regular

end Grading

end Cyc22.Rect
