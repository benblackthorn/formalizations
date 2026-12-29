module

public import Cyc22OrbitPhysicalSum
public import Cyc22OrbitAffineSites

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem c22Orbit_column_rescale {α β : Type} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (d : β → ℂ) (hd : ∀ j, d j ≠ 0) :
    (A * Matrix.diagonal d).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
  have h := Matrix.rank_mul_le_left (A * Matrix.diagonal d)
    (Matrix.diagonal fun j => (d j)⁻¹)
  have he : (A * Matrix.diagonal d) * (Matrix.diagonal fun j => (d j)⁻¹) = A := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, mul_assoc, mul_inv_cancel₀ (hd j), mul_one]
  rw [he] at h
  exact h

private theorem c22Orbit_moved_power (q : C22ProjectiveRoot) (g : C22OrbitMotion)
    (p : ZMod 2) (i j : Fin 22) :
    q.val ^ ((c22OrbitMoveSite g p i).val * j.val) =
      (q.val ^ (c22OrbitSlope g).val) ^ (i.val * j.val) *
        q.val ^ ((c22OrbitShift g p).val * j.val) := by
  have he : q.val ^ (c22OrbitMoveSite g p i).val =
      q.val ^ ((c22OrbitSlope g).val * i.val + (c22OrbitShift g p).val) :=
    (pow_eq_pow_mod _ q.property.pow_eq_one).symm
  rw [pow_mul q.val (c22OrbitMoveSite g p i).val j.val, he, pow_add, mul_pow,
    pow_mul q.val (c22OrbitSlope g).val i.val,
    pow_mul (q.val ^ (c22OrbitSlope g).val) i.val j.val,
    pow_mul q.val (c22OrbitShift g p).val j.val]

/-- The shift is a column scaling; the unit slope changes the primitive
root. This is not a same-entry claim for a fixed root. -/
theorem c22OrderedFourierMinor_rank_move_rows (q : C22ProjectiveRoot)
    (g : C22OrbitMotion) (p : ZMod 2) (U V : Finset (Fin 22)) :
    (c22OrderedFourierMinor q (c22OrbitMove g p U) V).rank =
      (c22OrderedFourierMinor q U V).rank := by
  let q' : C22ProjectiveRoot :=
    ⟨q.val ^ (c22OrbitSlope g).val,
      q.property.pow_of_coprime _ (c22OrbitSlope_unit g)⟩
  let e : ↥U ≃ ↥(c22OrbitMove g p U) :=
    Finset.equivMap (s := U) (f := c22OrbitEmbed g p)
  let A := c22OrderedFourierMinor q (c22OrbitMove g p U) V
  let d : ↥V → ℂ := fun j => q.val ^ ((c22OrbitShift g p).val * j.val.val)
  have h : A.submatrix e (Equiv.refl (↥V)) =
      c22OrderedFourierMinor q' U V * Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    change c22OrderedFourierMinor q (c22OrbitMove g p U) V (e i) j = _
    rw [Matrix.mul_diagonal, c22OrderedFourierMinor_entry, c22OrderedFourierMinor_entry]
    exact c22Orbit_moved_power q g p i.val j.val
  calc
    _ = (A.submatrix e (Equiv.refl (↥V))).rank :=
      (Matrix.rank_submatrix A e (Equiv.refl (↥V))).symm
    _ = (c22OrderedFourierMinor q' U V).rank := by
      rw [h]
      exact c22Orbit_column_rescale _ d fun _ => pow_ne_zero _ (q.property.ne_zero (by decide))
    _ = _ := c22OrderedFourierMinor_rank_root_independent q' q U V

/-- Two independent residue motions and two independent parity switches. -/
theorem c22OrderedFourierMinor_rank_move (q : C22ProjectiveRoot)
    (g h : C22OrbitMotion) (p t : ZMod 2) (U V : Finset (Fin 22)) :
    (c22OrderedFourierMinor q (c22OrbitMove g p U) (c22OrbitMove h t V)).rank =
      (c22OrderedFourierMinor q U V).rank := by
  rw [c22OrderedFourierMinor_rank_move_rows,
    (c22OrderedFourierMinor_rank_swap q U (c22OrbitMove h t V)).symm,
    c22OrderedFourierMinor_rank_move_rows, (c22OrderedFourierMinor_rank_swap q V U).symm]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
