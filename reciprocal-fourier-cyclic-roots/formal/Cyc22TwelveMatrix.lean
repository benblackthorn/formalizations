module

public import Cyc22TwelveRowFrame
public import Cyc22TwelveColumnLaws
public import Cyc22TwelveScale

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

theorem phase_split (q : C22ProjectiveRoot) (t w x u y : K) :
    phase q (push t w x * y) = phase q (push t w x * u) *
      phase q (x * (w*(y-u))) * phase q (t*(y-u)) := by
  rw [← phase_add, ← phase_add]
  congr 1
  unfold push
  ring

namespace RowFrame
variable {U V : Shore} (r : RowFrame U) (c : ColumnFrame V)

/-- Fourier rows in normalized coordinates indexed by major sites and two extra rows. -/
@[expose] def reduced (q : C22ProjectiveRoot) : r.Index → ↥V → ℂ
  | .inl x, j => phase q (x.val * c.v r.w j)
  | .inr b, j => bit (parity j.val) * (if b then phase q (c.v r.w j) else 1)

/-- Row phase from translation by the doubled column residue. -/
@[expose] def rowScale (q : C22ProjectiveRoot) (i : r.Index) :=
  phase q (residue (r.order i).val * c.u)

/-- Column factor from the major parity and the row translation. -/
@[expose] def columnScale (q : C22ProjectiveRoot) (j : ↥V) :=
  sign r.e (parity j.val) * phase q (r.t * (residue j.val - c.u))

theorem diagonal (q : C22ProjectiveRoot) (i : r.Index) (j : ↥V) :
    crtRows q U V (r.order i) j =
      r.rowScale c q i * r.reduced c q i j * r.columnScale c q j := by
  change sign (parity (r.raw i).val) (parity j.val) *
      phase q (residue (r.raw i).val * residue j.val) =
    phase q (residue (r.raw i).val * c.u) * r.reduced c q i j *
      (sign r.e (parity j.val) * phase q (r.t * (residue j.val - c.u)))
  cases i with
  | inl x =>
    simp only [raw, parity_site, residue_site, ColumnFrame.v, ColumnFrame.toKey, reduced]
    rw [phase_split q r.t r.w x.val c.u (residue j.val)]
    ring
  | inr b =>
    have he (x : K) := phase_split q r.t r.w x c.u (residue j.val)
    cases b
    · have h := he 0
      simp only [push, mul_zero, add_zero, zero_mul, phase_zero, mul_one] at h
      simp only [raw, parity_site, residue_site, sign_opp, reduced,
        Bool.false_eq_true, ite_false]
      rw [h]
      ring
    · have h := he 1
      simp only [push, mul_one, one_mul] at h
      simp only [raw, parity_site, residue_site, sign_opp, ite_true,
        ColumnFrame.v, ColumnFrame.toKey, reduced]
      rw [h]
      ring

theorem original_rank (q : C22ProjectiveRoot) :
    (c22OrderedFourierMinor q U V).rank < U.card ↔ dropRows (r.reduced c q) :=
  (positive_entry_drop q U V).trans
    (reindex_scale _ _ r.order (r.rowScale c q) (r.columnScale c q)
      (fun _ => phase_ne _ _) (fun _ => mul_ne_zero (sign_ne _ _) (phase_ne _ _))
      (r.diagonal c q))

end RowFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
