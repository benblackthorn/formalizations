module

public import Mathlib.Analysis.Complex.Basic

public section

/- Original coordinate labels and Fourier labels have opposite weights. There is no quotient by
reversal or transposition. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength

/-- Index group for the length-fourteen physical presentation. -/
abbrev Key := ZMod 14
/-- Disjoint union of the fourteen time and fourteen frequency sites. -/
abbrev Site := Key ⊕ Key
/-- Complex-valued signal on the fourteen positions. -/
abbrev Signal := Key → ℂ
/-- Linear functionals on signals indexed by the physical sites. -/
abbrev Forms := Site → Signal →ₗ[ℂ] ℂ

end RF.T41.Fourteen.PhysicalLength
