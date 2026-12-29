module

public import Cyc22BandEight54Physical
import Cyc22BandEightConstantBits
public import Cyc22BandSevenMajorityFiveListing
public import Cyc22BandSevenMajorityFiveForward
import Cyc22BandEight64NoHoleEqualMeanRankUpper

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
  renaming wave → generator

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount shortPair phase_nat_mod)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantFourier
  renaming opposite_bit → bit_opp

private theorem raw_phase (q : C22ProjectiveRoot) (u d : K) (m n : ℕ) :
    phase q (u*(m : K)*(d*(n : K))) = generator q u d ^ (m*n) := by
  have ex : u*(m : K)*(d*(n : K)) = (((u*d).val*(m*n) : ℕ) : K) := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
    ring
  rw [ex,generator,← pow_mul (q.val^12) (u*d).val]
  exact phase_nat_mod (primitive q).pow_eq_one _

/-- No global injectivity of the residues is required. The actual
parity labels on both shores determine the lower-right minus sign. -/
theorem signed_rank (q : C22ProjectiveRoot) {U V : Shore} (α β : Fin 2)
    (z u c d : K) (r : Fin 462) (b : Fin 7 → ℕ)
    (hu : U.card = 7) (hv : V.card = 7)
    (hl : keys U α = mount z u (longSet r))
    (hs : keys U (opp α) = shortPair z u)
    (hp : keys V β = mount c d (posKeys b))
    (hn : keys V (opp β) = mount c d (negKeys b)) :
    (c22OrderedFourierMinor q U V).rank =
      (bank (generator q u d) (rowExponents r) b).rank := by
  obtain ⟨e,he⟩ := realized_order U α z u (n := 5) (m := 2) (rowExponents r) hu
    (by rw [row_read]; exact hl) (by rw [dyad_mounted]; exact hs)
  obtain ⟨f,hf⟩ := realized_order V β c d (n := 4) (m := 3) b hv hp hn
  let R (i : Fin 7) :=
    (if i.val < 5 then 1 else bit β) * phase q (u*(rowExponents r i : K)*c)
  let C (j : Fin 7) :=
    sign α (parity (f j).val) * phase q (z*AdjFold.Twelve.residue (f j).val)
  have hr : (Matrix.diagonal R).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ (phase_ne q _)
    split
    · exact one_ne_zero
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hc : (Matrix.diagonal C).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (sign_ne α _) (phase_ne q _)
  have eq : (c22OrderedFourierMinor q U V).submatrix e f =
      Matrix.diagonal R * bank (generator q u d) (rowExponents r) b * Matrix.diagonal C := by
    apply Matrix.ext
    intro i j
    have ex : phase q (AdjFold.Twelve.residue (e i).val * AdjFold.Twelve.residue (f j).val) =
        phase q (u*(rowExponents r i : K)*c) * phase q (z*AdjFold.Twelve.residue (f j).val) *
          generator q u d ^ (rowExponents r i*b j) := by
      rw [← raw_phase,← phase_add,← phase_add]
      apply congrArg (phase q)
      rw [(he i).2,(hf j).2]
      ring
    rw [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,entry,ex,(he i).1]
    unfold R C bank
    by_cases hi : i.val < 5
    · simp only [hi,ite_true,true_or]
      ring
    · by_cases hj : j.val < 4
      · simp only [hi,hj,ite_false,ite_true,false_or,(hf j).1,sign_opp]
        ring
      · simp only [hi,hj,ite_false,false_or,(hf j).1,sign_opp,bit_opp]
        ring
  rw [← Matrix.rank_submatrix _ e f,eq,
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hc,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hr]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
