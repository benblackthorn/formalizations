module

public import Cyc22SquareTieLabels
import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.C22PrimeNewton (balanced_raw)

/-- All widths, either dominant parity, with arbitrary doubled residues.
It is not required that the two masks use the same majority parity. -/
theorem equal_minority_rank (q : C22ProjectiveRoot) (U V : Shore)
    (hc : U.card = V.card) (hm : bandMinority U = bandMinority V) :
    (c22OrderedFourierMinor q U V).rank = U.card := by
  let S := splitMask (p := 11) U
  let w := c22ActualCRTPrimeRoot q
  have hw : IsPrimitiveRoot w 11 := c22ActualCRTPrimeRoot_isPrimitiveRoot q
  have he : Function.Injective (fun i : Fin S.a => w ^ S.x i.val) := by
    unfold Split.x
    refine residue_injective (p := 11) (t := 5) (U := U) hw rfl
      (fun i : Fin S.a => S.e (Sum.inl i)) ?_ ?_
    · exact fun _ _ h => Sum.inl.inj (S.e.injective h)
    · intro i j
      rw [S.even,S.even]
  have ho : Function.Injective (fun i : Fin S.b => w ^ S.y i.val) := by
    unfold Split.y
    refine residue_injective (p := 11) (t := 5) (U := U) hw rfl
      (fun i : Fin S.b => S.e (Sum.inr i)) ?_ ?_
    · exact fun _ _ h => Sum.inr.inj (S.e.injective h)
    · intro i j
      rw [S.odd,S.odd]
  have hm' : max S.a S.b = max (keys V 0).card (keys V 1).card := by
    rw [split_majority,key_majority]
    have hu := majority_doubles U
    have hv := majority_doubles V
    unfold bandMinority at hm
    omega
  have hs := S.card.trans (hc.trans (key_total V).symm)
  have hcol : Fintype.card ↥V = S.a + S.b :=
    (Fintype.card_coe V).trans (hc.symm.trans S.card.symm)
  have h := balanced_raw hw S.x S.y he ho hs hm' hcol (split_covered V 0) (split_covered V 1)
  rw [S.raw_eq hw.pow_eq_one,Matrix.rank_submatrix,split_to_original q,S.card] at h
  exact h

theorem ties_proved (q : C22ProjectiveRoot) : BandTieFull q :=
  fun U V hc _ _ hm => equal_minority_rank q U V hc hm

/-- Eliminate the tie hypothesis, not any numerical premise. -/
theorem euler_of_five {q : C22ProjectiveRoot} (g : CentralMirror q)
    (h : SimpleCounts q) (f : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) :=
  euler_of_labelled ⟨g,h,ties_proved q,f⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
