module

public import BHCataloguePivot
public import BHCatalogueReal
public import BHCatalogueRational

/-! Physical ranks for an arbitrary certified catalogue table. -/

public section

namespace BHCatalogue

open BHPrintedPair.P8 (atFirst)

variable {e : Board} {d : ℕ}

/-- The real pivot count is the real dephased defect of the labelled matrix. -/
theorem real_rank {B} (p : Pivot true (Real.sqrt 2) e d B) :
    Module.finrank ℝ ↥(Submodule.span ℝ (atFirst Complex.ofRealHom (matrix e) 0)) = d := by
  rw [← system_real e]
  exact p.finrank

/-- The rational pivot count is the rational dephased defect of the labelled matrix. -/
theorem rat_rank {B} (p : Pivot false (0 : ℚ) e d B) :
    Module.finrank ℚ ↥(Submodule.span ℚ (atFirst (Rat.castHom ℂ) (matrix e) 0)) = d := by
  rw [← system_rat e]
  exact p.finrank

end BHCatalogue
