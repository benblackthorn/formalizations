module

public import Cyc22SquareLoss
public import Cyc22SquareOppositeSix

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

theorem loss_directions {q : ℂ} (hq : IsPrimitiveRoot q 22) (m : ℕ) (p : Cell) :
    p∈losses q m ↔ p∈positive q m ∨ p.swap∈positive q m := by
  rw [signed_loss_iff,positive,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨inW,defect⟩
    obtain ⟨h,a⟩ := Finset.mem_filter.mp inW
    have g := ((squares_read p).mp h).2
    have good : p∈paired selected := by
      by_contra n
      have r := quiet_rank hq p h n
      omega
    have hit := (charged_width p m).mpr ⟨good,a⟩
    rw [paired,Finset.mem_union,swap_mem] at hit
    exact hit.elim (fun v => .inl ⟨v,defect⟩)
      (fun v => .inr ⟨v,by rw [rank_turn q p g]; exact defect⟩)
  · rintro (⟨h,d⟩|⟨h,d⟩)
    · exact ⟨charged_inside m (Finset.mem_union.mpr (.inl h)),d⟩
    · have w : p∈width m :=
        charged_inside m (Finset.mem_union.mpr (.inr ((swap_mem p _).mpr h)))
      have g := (width_iff p m).mp w
      rw [rank_turn q p (g.1.trans g.2.1.symm)] at d
      exact ⟨w,d⟩

end Singleton

end Regular

end Grading

end Cyc22.Rect
