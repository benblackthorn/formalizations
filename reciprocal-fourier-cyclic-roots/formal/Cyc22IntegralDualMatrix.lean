module

public import Cyc22IntegralDualCore
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators

noncomputable section

namespace IntegralDual

variable (Z : Keys)

/-- Pick the order once; both identities use the identical equivalence. -/
@[expose] def site (i : Fin Z.card) : ZMod 11 := (Z.equivFin.symm i).val

theorem site_in (i : Fin Z.card) : site Z i ∈ Z := (Z.equivFin.symm i).property

theorem site_injective : Function.Injective (site Z) := by
  intro i j h
  exact Z.equivFin.symm.injective (Subtype.ext h)

theorem site_recover (x : ZMod 11) (hx : x ∈ Z) : site Z (Z.equivFin ⟨x,hx⟩) = x := by
  rw [site,Equiv.symm_apply_apply]

/-- Integer Vandermonde matrix on the representatives of the ordered residue set. -/
@[expose] def integral : Matrix (Fin Z.card) (Fin Z.card) ℤ :=
  Matrix.vandermonde (fun i => ((site Z i).val : ℤ))

theorem unit_det : ((integral Z).det : ZMod 11) ≠ 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let φ := Int.castRingHom (ZMod 11)
  have hm : φ.mapMatrix (integral Z) = Matrix.vandermonde (site Z) := by
    ext i j
    change φ (((site Z i).val : ℤ) ^ j.val) = site Z i ^ j.val
    rw [map_pow,map_natCast,ZMod.natCast_zmod_val]
  change φ (integral Z).det ≠ 0
  rw [RingHom.map_det,hm]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (site_injective Z)

theorem scaled (d : ℤ) (i j : Fin Z.card) :
    (d • (1 : Matrix (Fin Z.card) (Fin Z.card) ℤ)) i j =
      if i = j then d else 0 := by
  change d * (1 : Matrix (Fin Z.card) (Fin Z.card) ℤ) i j = _
  rw [Matrix.one_apply]
  split <;> simp

/-- Entry of the Vandermonde adjugate extended by zero outside its index range. -/
@[expose] def coeff (r : ℕ) (x : ZMod 11) : ℤ :=
  if hr : r < Z.card then
    if hx : x ∈ Z then (integral Z).adjugate ⟨r,hr⟩ (Z.equivFin ⟨x,hx⟩)
    else 0
  else 0

theorem coeff_site (r j : Fin Z.card) :
    coeff Z r.val (site Z j) = (integral Z).adjugate r j := by
  rw [coeff,dite_eq_left r.isLt,dite_eq_left (site_in Z j)]
  have h : Z.equivFin ⟨site Z j,site_in Z j⟩ = j := by
    apply site_injective Z
    rw [site_recover]
  rw [h]

end IntegralDual

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
