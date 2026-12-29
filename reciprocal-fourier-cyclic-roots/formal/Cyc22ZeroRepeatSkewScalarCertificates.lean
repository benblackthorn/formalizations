module

public import Cyc22ZeroRepeatNonconstantCubicMoments

import Mathlib.Data.Finset.Powerset

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Six centered majority-column types, with G,H,J exactly the original
labelled charts (not the intermediate N-centered AP or skew normal forms). -/
@[expose] def centeredColumnChart (t : Fin 6) : Finset K :=
  (![ {0,1,-1,2,-2}, {0,1,-1,3,-3}, {0,1,2,3,5},
      {1,-1,2,3,-5}, {4,-4,2,3,-5}, {1,3,4,5,9}] : Fin 6 → Finset K) t

/-- Three explicit triples for the minor skew column charts. -/
@[expose] def skewNChart (t : Fin 3) : Finset K :=
  (![ {-2,-3,-4}, {-2,4,5}, {1,-2,5}] : Fin 3 → Finset K) t

/-- Centered column chart corresponding to the selected skew case. -/
@[expose] def skewCChart (t : Fin 3) : Finset K :=
  centeredColumnChart ⟨t.val+2,Nat.lt_trans (Nat.add_lt_add_right t.isLt 2) (by decide)⟩

/-- Exactly the centered scalar five-subsets, not original 22-site shores. -/
@[expose] def centeredFiveSets : Finset (Finset K) :=
  (Finset.univ.powersetCard 5).filter fun S => (∑ x ∈ S,x) = 0

/-- Finite coverage of centered size-five types (42 possible centered sets).
The existence of the scalar is checked without knowing N or a Fourier rank. -/
theorem centered_five_scalar_cover :
    ∀ S : ↥centeredFiveSets, ∃ (t : Fin 6) (scale : K),
      scale ≠ 0 ∧ S.val = (centeredColumnChart t).image (fun x => scale*x) := by decide

/-- This is the finite scalar expression for original residual derivative
moments; on disjoint C,N it agrees with P_C(l)/P_N'(l). -/
@[expose] def normalizedAffineScreen (C N : Finset K) (j : ℕ) : K :=
  ∑ l ∈ N, (keyRootValue C l / keyRootValue (N.erase l) l)*l^j

/-- Allowed combinations of a skew chart index and minor triple. -/
@[expose] def skewSurvivor (t : Fin 6) (N : Finset K) : Prop :=
  (t = 2 ∧ N = skewNChart 0) ∨ (t = 3 ∧ N = skewNChart 1) ∨
    (t = 4 ∧ N = skewNChart 2)

private theorem inverse_pow_nine (x : K) : x⁻¹ = x^9 := by
  by_cases hx : x = 0
  · simp [hx]
  exact inv_eq_of_mul_eq_one_right
    ((by decide : ∀ z : K, z ≠ 0 → z * z^9 = 1) x hx)

/-- Six finite subchecks, each ranging over exactly twenty complement
triples. The guard tests the actual normalized affine remainder, not a
model Fourier determinant, a product mask, or an assumed rank. -/
theorem centered_column_affine_cut (t : Fin 6) :
    ∀ N : ↥((centeredColumnChart t)ᶜ.powersetCard 3),
      normalizedAffineScreen (centeredColumnChart t) N.val 0 = 0 →
      normalizedAffineScreen (centeredColumnChart t) N.val 1 ≠ 0 →
      skewSurvivor t N.val := by
  simp only [skewSurvivor,normalizedAffineScreen,div_eq_mul_inv,inverse_pow_nine]
  fin_cases t <;> decide +kernel

/-- Slope for each of the three surviving skew cases. -/
@[expose] def skewSlope (t : Fin 3) : K := (![5,4,4] : Fin 3 → K) t
/-- Intercept for each of the three surviving skew cases. -/
@[expose] def skewIntercept (t : Fin 3) : K := (![6,1,3] : Fin 3 → K) t
/-- Tabulated sum parameter for each skew chart. -/
@[expose] def skewS (t : Fin 3) : K := (![2,7,4] : Fin 3 → K) t
/-- Tabulated product parameter for each skew chart. -/
@[expose] def skewP (t : Fin 3) : K := (![4,2,4] : Fin 3 → K) t
/-- Second moment parameter for each skew chart. -/
@[expose] def skewQ2 (t : Fin 3) : K := (![5,4,7] : Fin 3 → K) t
/-- Auxiliary eta value for each skew chart. -/
@[expose] def skewEta (t : Fin 3) : K := (![3,4,3] : Fin 3 → K) t
/-- Half the normalized gap of the paired row residues. -/
@[expose] def skewHalfGap (t : Fin 3) : K := (![5,4,5] : Fin 3 → K) t

/-- Match the authenticated G,H,J scalar records to the literal chart keys.
An admissible affine remainder at the normalized chart is unique (two
distinct keys suffice); this source records its actual values on all three. -/
theorem skew_chart_scalar_records (t : Fin 3) :
    (∀ k ∈ skewNChart t, keyRootValue (skewCChart t) k = skewSlope t*k+skewIntercept t) ∧
    (∑ k ∈ skewNChart t,k) = skewS t ∧
    (∑ k ∈ (skewCChart t)ᶜ,k^2) = skewQ2 t ∧
    (∑ k ∈ skewNChart t,k^2) = (skewS t)^2-2*skewP t ∧
    skewS t*skewSlope t+skewIntercept t ≠ 0 ∧
    5*skewQ2 t*skewSlope t-
      3*(((skewS t)^2-skewP t)*skewSlope t+skewS t*skewIntercept t) ≠ 0 ∧
    (3*skewEta t-6)*(skewS t*skewSlope t+skewIntercept t)+4*skewS t*skewSlope t = 0 := by
  fin_cases t <;> decide

/-- Standard skew omissions at zero, plus or minus one and plus or minus three. -/
@[expose] def standardSkewRow : Finset K := {0,1,-1,3,-3}

/-- Only normalized centered scalar five-sets are considered. The half-gap
is the actual scaling parameter, so there is no row/shore quotient. -/
theorem centered_row_skew_cut (t : Fin 3) :
    ∀ Z : ↥centeredFiveSets,
      (∑ x ∈ Z.val,x^2) = skewEta t →
      (∑ x ∈ Z.val,x^3) = 0 →
        Z.val = standardSkewRow.image (fun x => x/skewHalfGap t) := by
  simp only [div_eq_mul_inv,inverse_pow_nine]
  fin_cases t <;> decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
