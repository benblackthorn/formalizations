module

public import Cyc22EraseFourBracket

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Vector of leg polynomials at a fixed second index. -/
@[expose] def limb (m : ℕ) (v : Key) : Vec P := fun x => leg m x v

theorem limb_eq (m : ℕ) (v : Key) : limb m v = times (B*geom m) (stem m v) := by
  funext x
  exact leg_eq m x v

/-- Two-row determinant of a pair of leg vectors. -/
@[expose] def two (m n : ℕ) (v j l : Key) : P := wedge j l (limb m v) (limb n v)

/-- Three-row determinant of three leg vectors. -/
@[expose] def three (m n r : ℕ) (v j l c : Key) : P :=
  bracket j l c (limb m v) (limb n v) (limb r v)

/-- Subtract the initial row, and expand at the initial zero-exponent
column. The remaining two- or three-square keeps the printed order. -/
theorem two_factor (m n : ℕ) (v j l : Key) : B^3 ∣ two m n v j l := by
  refine ⟨geom m * geom n * wedge j l (stem m v) (delta m n v), ?_⟩
  rw [two, limb_eq, limb_eq, wedge_scale, shear m n, wedge_shear]
  ring

theorem three_factor (m n r : ℕ) (v j l c : Key) : B^6 ∣ three m n r v j l c := by
  obtain ⟨z,h⟩ := core m n r v j l c
  refine ⟨geom m * geom n * geom r * z, ?_⟩
  rw [three, limb_eq, limb_eq, limb_eq, bracket_scale, h]
  ring

/-- Quotient chosen from the factorization of a three-leg determinant. -/
@[expose] def reduced (m n r : ℕ) (v j l c : Key) : P :=
  Classical.choose (three_factor m n r v j l c)

theorem read_three (m n r : ℕ) (v j l c : Key) :
    three m n r v j l c = B^6 * reduced m n r v j l c :=
  Classical.choose_spec (three_factor m n r v j l c)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
