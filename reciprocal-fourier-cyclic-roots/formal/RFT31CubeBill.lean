module

public import RFT31CubeUnits
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

variable {u c : ℂ}

/-- Chosen integral price of a represented phase class and zero outside the classes. -/
noncomputable abbrev charge (hu : IsPrimitiveRoot u 3) (e : Packet s) (c : ℂ) : ℤ :=
  if hc : c ∈ classes e then (sector_price hu e hc).choose else 0

/-- Sum of the prices of the represented phase classes. -/
noncomputable abbrev bill (hu : IsPrimitiveRoot u 3) (e : Packet s) : ℤ :=
  ∑ c ∈ classes e, charge hu e c

theorem charge_spec (hu : IsPrimitiveRoot u 3) (e : Packet s) (hc : c ∈ classes e) :
    0 ≤ charge hu e c ∧ mass (sector e c) = (charge hu e c : ℂ) := by
  rw [charge, dite_eq_left hc]
  exact (sector_price hu e hc).choose_spec

theorem bill_cast (hu : IsPrimitiveRoot u 3) (e : Packet s) :
    (bill hu e : ℂ) = fee e := by
  rw [bill, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ hc => (charge_spec hu e hc).2.symm

theorem charge_pos (hu : IsPrimitiveRoot u 3) (e : Packet s)
    (hc : c ∈ classes e) (h : sector e c ≠ 0) :
    1 ≤ charge hu e c := by
  obtain ⟨hl, he⟩ := charge_spec hu e hc
  have hh : charge hu e c ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at he
    exact mass_ne h he
  omega

theorem active (e : Packet s) (h : value e ≠ 0) :
    ∃ t ∈ classes e, sector e t ≠ 0 := by
  by_contra! hn
  apply h
  rw [← sector_sum]
  exact Finset.sum_eq_zero hn

theorem charge_le (hu : IsPrimitiveRoot u 3) (e : Packet s)
    (hc : c ∈ classes e) : charge hu e c ≤ bill hu e :=
  Finset.single_le_sum (f := charge hu e) (fun _ hj => (charge_spec hu e hj).1) hc

theorem positive_bill (hu : IsPrimitiveRoot u 3) (e : Packet s) (h : value e ≠ 0) :
    1 ≤ bill hu e := by
  obtain ⟨c, hc, hn⟩ := active e h
  exact (charge_pos hu e hc hn).trans (charge_le hu e hc)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
