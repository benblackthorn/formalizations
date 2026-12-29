module

public import Cyc22BandEight64NoHoleShoreSets
import Cyc22DigitsLabel
public import Cyc22BandEight64NoHoleUnequalAffine
public import Cyc22BandEight64NoHoleUnequalPermutation

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {U V : Shore} {a : Fin 2}

/-- Normalize the column scale without changing either slot order. -/
@[expose] def scaled (L : Orders U V a) (d : K) (j : Fin 8) : K :=
  L.w j / (L.step * d)

/-- Power of the twelfth-power root scaled by the row half-gap. -/
@[expose] def unitRoot (L : Orders U V a) (q : C22ProjectiveRoot) (d : K) : ℂ :=
  (q.val^12)^(L.step*d).val

theorem unit_primitive (L : Orders U V a) (q : C22ProjectiveRoot) (d : K) (hd : d ≠ 0) :
    IsPrimitiveRoot (unitRoot L q d) 11 := by
  have cop : ∀ z : K, z ≠ 0 → z.val.Coprime 11 := by decide
  exact (primitive q).pow_of_coprime _ (cop _ (mul_ne_zero L.step_ne hd))

theorem scaled_inj (L : Orders U V a) (d : K) (hd : d ≠ 0) (i j : Fin 8)
    (same : i.val < 4 ↔ j.val < 4) (he : scaled L d i = scaled L d j) :
    i = j := by
  have h := congrArg (fun x => x * (L.step*d)) he
  have w : L.w i = L.w j := by
    simpa only [scaled,div_mul_cancel₀ _ (mul_ne_zero L.step_ne hd)] using h
  have r : keyResidue (L.cols i).val = keyResidue (L.cols j).val := by
    rw [L.physical_col i,L.physical_col j,w]
  have b : parity (L.cols i).val = parity (L.cols j).val := by
    simp only [L.col_tag,same]
  apply L.cols.injective
  apply Subtype.ext
  calc
    _ = site (parity (L.cols i).val) (keyResidue (L.cols i).val) := by rw [site_of_coord]
    _ = site (parity (L.cols j).val) (keyResidue (L.cols j).val) := by rw [b,r]
    _ = _ := by rw [site_of_coord]

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  (recover_half)

private theorem pullback (L : Orders U V a) (d : K) (hd : d ≠ 0) (j : Fin 8)
    (x : K) (read : L.w j = L.step*(x-L.center)) :
    x = L.center + d * scaled L d j := by
  have clear : L.step * d * scaled L d j = L.w j :=
    mul_div_cancel₀ _ (mul_ne_zero L.step_ne hd)
  rw [read,mul_assoc] at clear
  rw [mul_left_cancel₀ L.step_ne clear,add_comm,sub_add_cancel]

theorem scaled_even (L : Orders U V a) (d : K) (hd : d ≠ 0) :
    keys V 0 = mount L.center d (evenSet (scaled L d)) :=
  recover_half L.P (fun i => scaled L d (i.castAdd 4)) _ _
    (fun i => pullback L d hd _ _ (L.col_even i))

theorem scaled_odd (L : Orders U V a) (d : K) (hd : d ≠ 0) :
    keys V 1 = mount L.center d (oddSet (scaled L d)) := by
  have h := recover_half L.N (fun i => scaled L d (Fin.natAdd 4 i)) L.center d
    (fun i => pullback L d hd _ _ (L.col_odd i))
  rw [show opp (0 : Fin 2) = 1 by decide] at h
  exact h

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
