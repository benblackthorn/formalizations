module

public import BHP3GaussRestriction

public section

/- A single phase and a single ring homomorphism identify all four blocks.
No power or independent change of root is inferred from a determinant. -/
namespace BHP3Rect.Gauss

variable {K S : Type*} [CommRing K] [CommRing S]

theorem map_generic (ρ : K →+* S) (z : K) :
    (genericBlock z).map ρ = genericBlock (ρ z) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [genericBlock, map_ofNat]

theorem map_special (ρ : K →+* S) (z : K) :
    (specialBlock z).map ρ = specialBlock (ρ z) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [specialBlock, map_ofNat]

-- Test the lifted integral columns, not the rank of either special-fibre kernel.

-- Neither d nor any division is needed in the integral ring K.

end BHP3Rect.Gauss
