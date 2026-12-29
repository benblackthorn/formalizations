module

public import Cyc22TwelveSingleSevenHole
public import Cyc22TwelveRowFrame

/-! Column coordinate v=w(y−z) has nonzero image. Its sign is read from the original shore. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)

variable {U V : Shore}

/-- Column residue normalized relative to the hole by the row scale. -/
@[expose] noncomputable def column (r : RowFrame U) (c : Hole V) (j : ↥V) : K :=
  r.w * (residue j.val - c.z)

/-- Word recording column parity after undoing the normalization. -/
@[expose] noncomputable def stamp (r : RowFrame U) (c : Hole V) (v : K) : ℂ :=
  if c.z + r.w⁻¹ * v ∈ keys V 0 then 1 else -1

theorem column_ne (r : RowFrame U) (c : Hole V) (j : ↥V) :
    column r c j ≠ 0 :=
  mul_ne_zero r.unit (sub_ne_zero.mpr (seen_in_hole c j))

theorem column_full (r : RowFrame U) (c : Hole V) {v : K} (hv : v ≠ 0) :
    ∃ j : ↥V, column r c j = v := by
  have hn : c.z + r.w⁻¹ * v ≠ c.z :=
    fun e => mul_ne_zero (inv_ne_zero r.unit) hv (add_left_cancel (e.trans (add_zero _).symm))
  obtain ⟨j,hj⟩ := column_of_key c hn
  exact ⟨j, by rw [column, hj, add_sub_cancel_left, mul_inv_cancel_left₀ r.unit]⟩

theorem column_stamp (r : RowFrame U) (c : Hole V) (j : ↥V) :
    stamp r c (column r c j) = bit (parity j.val) := by
  rw [stamp, column, inv_mul_cancel_left₀ r.unit,
    show c.z + (residue j.val - c.z) = residue j.val by ring]
  have h := key_read j
  generalize parity j.val = e at h ⊢
  fin_cases e
  · change residue j.val ∈ keys V 0 at h
    rw [ite_eq_left h]
    exact bit_zero.symm
  · have hn := fun (ha : residue j.val ∈ keys V 0) => Finset.disjoint_left.mp c.apart ha h
    rw [ite_eq_right hn]
    exact bit_one.symm

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
