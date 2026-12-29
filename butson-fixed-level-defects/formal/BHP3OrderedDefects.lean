module

public import BHLinearDephase
public import BHP3OrderedCells

public section

/- Defects of the input matrix itself. The coefficient carries no
implicit reference to an exponent function or a recomputed matrix. -/
namespace BHP3Rect.Numbered
open Butson.LinearDephase

variable {I K : Type} [Fintype I] [Field K]

/-- Real and rational defects in that order, with the same index fixed on both axes. -/
@[expose] noncomputable def defects (H : Matrix I I ℂ) (a : I) : ℕ × ℕ :=
  (Module.finrank ℝ ↥(rows Complex.ofRealHom H ⊓ anchored ℝ a),
   Module.finrank ℚ ↥(rows (Rat.castHom ℂ) H ⊓ anchored ℚ a))

end BHP3Rect.Numbered
