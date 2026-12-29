module

public import Cyc22TwelveSingleSevenLabels

/-! The two Bool labels are the actual minority rows t and t+w. Neither is lost at an overlap. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

variable {U V : Shore}

/-- Normalized residue assigned to a major row or one of the two remaining rows. -/
@[expose] noncomputable def coord (r : RowFrame U) : r.Index → K
  | .inl i => i.val
  | .inr false => 0
  | .inr true => 1

/-- Sign factor for a normalized row and a column in the single-hole reduction. -/
@[expose] noncomputable def shade (r : RowFrame U) (c : Hole V) :
    r.Index → ↥V → ℂ
  | .inl _, _ => 1
  | .inr _, j => stamp r c (column r c j)

theorem original_residue (r : RowFrame U) (i : r.Index) :
    residue (r.order i).val = push r.t r.w (coord r i) := by
  cases i with
  | inl x => exact residue_site r.e (push r.t r.w x.val)
  | inr b =>
    change residue (site (opp r.e) (if b then r.t + r.w else r.t)) = _
    rw [residue_site]
    cases b <;> simp [coord, push]

theorem original_sign (r : RowFrame U) (c : Hole V) (i : r.Index) (j : ↥V) :
    sign (parity (r.order i).val) (parity j.val) =
      sign r.e (parity j.val) * shade r c i j := by
  cases i with
  | inl x =>
    change sign (parity (site r.e (push r.t r.w x.val))) _ = _ * 1
    rw [parity_site, mul_one]
  | inr b =>
    change sign (parity (site (opp r.e) (if b then r.t + r.w else r.t))) _ =
      _ * stamp r c (column r c j)
    rw [parity_site, sign_opp, column_stamp]

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
