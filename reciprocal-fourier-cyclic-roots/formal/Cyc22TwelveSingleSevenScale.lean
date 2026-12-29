module

public import Cyc22TwelveSingleSevenOrder
public import Cyc22TwelveRank
import Cyc22TwelveScale
import Cyc22TwelveMatrix

/-! The original row order pulled back along its bijection and two nonvanishing complex gauges on
  the fixed original matrix. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

variable {U V : Shore}

/-- Fourier entry in normalized coordinates with its row-dependent sign. -/
@[expose] noncomputable def reduced (q : C22ProjectiveRoot)
    (r : RowFrame U) (c : Hole V) (i : r.Index) (j : ↥V) : ℂ :=
  shade r c i j * phase q (coord r i * column r c j)

theorem rank_iff_reduced (q : C22ProjectiveRoot) (r : RowFrame U) (c : Hole V) :
    (c22OrderedFourierMinor q U V).rank < U.card ↔ dropRows (reduced q r c) := by
  rw [positive_entry_drop]
  refine reindex_scale _ _ r.order
    (fun i => phase q (push r.t r.w (coord r i) * c.z))
    (fun j => sign r.e (parity j.val) * phase q (r.t * (residue j.val - c.z)))
    (fun i => phase_ne q _) (fun j => mul_ne_zero (sign_ne _ _) (phase_ne q _)) ?_
  intro i j
  change sign (parity (r.order i).val) (parity j.val) *
    phase q (residue (r.order i).val * residue j.val) = _
  rw [original_sign r c i j, original_residue,
    phase_split q r.t r.w (coord r i) c.z (residue j.val)]
  unfold reduced column
  ring

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
