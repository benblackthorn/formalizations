module

public import Cyc22SquareAmountGeometry
public import Cyc22SquareRows

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

/-- W_m is *twice* the directed payment, even at eleven. This
computation contains no complement: the outer fold performs that part. -/
theorem both_orders (q : ℂ) (hq : IsPrimitiveRoot q 22) (m : ℕ) :
    Wt q m=2*amount q m := by
  have localEq : (∑ p∈paired (admitted m m),Orbit.signed q p) =
      ∑ p∈width m,Orbit.signed q p := by
    apply Finset.sum_subset (charged_inside m)
    intro p h n
    obtain ⟨k,g⟩ := Finset.mem_filter.mp h
    have bad : p∉paired selected := fun a => n ((charged_width p m).mpr ⟨a,g⟩)
    have a := quiet_rank hq p k bad
    have b := ((squares_read p).mp k).2
    simp [Orbit.signed_eq,a,b]
  rw [Wt,Over.same_sum,← localEq,paired,Finset.sum_union (no_second_price m),
    transpose_sum,amount]
  ring

end Regular

end Grading

end Cyc22.Rect
