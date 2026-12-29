module

public import BHP9FreshRayAction

public section

/- First check the definitional gate at the original generators.
   This is stronger than a projective comparison of the letters. -/
namespace BHP9.Fresh.Scan.Gate.PhysicalOrigin

theorem projection (u : Unit12) : image u = basic u := lift_basic u

theorem cells : CellsAtOrigin image := by
  rw [show image = basic from funext projection]
  exact basic_cells

end BHP9.Fresh.Scan.Gate.PhysicalOrigin
