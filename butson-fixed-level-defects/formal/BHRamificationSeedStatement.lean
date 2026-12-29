module

public import BHRamificationStatement

public section

noncomputable section

namespace BHRamification

open BHPrintedPair.P8 (base)

/-- The two companion lists determine the three adjacent blocks, and the
squared determinant moduli are 4, 8 and 8 in the printed frame. -/
@[expose] def frameTests : Prop :=
  (fun j => mate z0 (x0 j)) = ![-Complex.I,-Complex.I,Complex.I] →
  (fun j => mate (tr z0) (p0 j)) = ![Complex.I,Complex.I,-Complex.I] →
  block (frame base) false false = corner z0 ∧
  block (frame base) false true = side z0 x0 ∧
  block (frame base) true false = (side (tr z0) p0).transpose ∧
  ‖(corner z0).det‖ ^ 2 = 4 ∧
  ‖(side z0 x0).det‖ ^ 2 = 8 ∧
  ‖(side (tr z0) p0).det‖ ^ 2 = 8 ∧
  (corner z0).det ≠ 0 ∧ (side z0 x0).det ≠ 0 ∧ (side (tr z0) p0).det ≠ 0

end BHRamification
end
