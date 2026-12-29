module

import Cyc22DigitsLabel
public import Cyc22BandEight54Bank
public import Cyc22BandEight64FullSignedPhysical
public import Cyc22BandEight64NoHoleEqualMeanRankUpper

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

/-- Four cardinalities on the original labelled layers. -/
structure Shape (U V : Shore) (a : Fin 2) : Prop where
  x : (keys U a).card = 5
  y : (keys U (opp a)).card = 3
  p : (keys V 0).card = 4
  n : (keys V 1).card = 4

theorem orient {U V : Shore} (hu : U.card = 8) (hv : V.card = 8)
    (five : majority U = 5) (four : majority V = 4) :
    ∃ a : Fin 2, Shape U V a := by
  obtain ⟨a,hx,hy⟩ : ∃ b : Fin 2, (keys U b).card = 5 ∧ (keys U (opp b)).card = 3 := by
    obtain ⟨sum,big,_⟩ := ConstantRows.oriented_sizes U 0
    rw [hu] at sum
    rw [five] at big
    rcases le_total (keys U (opp 0)).card (keys U 0).card with h | h
    · rw [max_eq_left h] at big
      exact ⟨0,big,by omega⟩
    · rw [max_eq_right h] at big
      refine ⟨opp 0,big,?_⟩
      rw [show opp (opp (0 : Fin 2)) = 0 by decide]
      omega
  obtain ⟨sum,big,_⟩ := ConstantRows.oriented_sizes V 0
  rw [hv,show opp (0 : Fin 2) = 1 by decide] at sum
  rw [four,show opp (0 : Fin 2) = 1 by decide] at big
  obtain ⟨hp,hn⟩ := max_le_iff.mp big.le
  exact ⟨a,hx,hy,by omega,by omega⟩

/-- Wave from the twelfth power of the root at a product of residues. -/
@[expose] def wave (q : C22ProjectiveRoot) (d e : K) : ℂ := (q.val^12)^(d*e).val

theorem wave_primitive (q : C22ProjectiveRoot) {d e : K} (hd : d ≠ 0) (he : e ≠ 0) :
    IsPrimitiveRoot (wave q d e) 11 := by
  have cop : ∀ z : K, z ≠ 0 → z.val.Coprime 11 := by decide
  exact (primitive q).pow_of_coprime _ (cop _ (mul_ne_zero hd he))

private theorem wave_read (q : C22ProjectiveRoot) (d e : K) (m n : ℕ) :
    phase q (d*e*(m : K)*(n : K)) = (wave q d e)^(m*n) := by
  have ex : d*e*(m : K)*(n : K) = (((d*e).val*(m*n) : ℕ) : K) := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val,mul_assoc]
  rw [ex,wave,← pow_mul (q.val^12) (d*e).val]
  exact phase_nat_mod (primitive q).pow_eq_one _

/-- This equality holds before considering a singularity. In particular,
the two copies of a shared residue remain separate row or column slots. -/
theorem ordered_rank (q : C22ProjectiveRoot) {U V : Shore} (a : Fin 2)
    (R : Fin 8 ≃ ↥U) (C : Fin 8 ≃ ↥V)
    (A B : Fin 8 → ℕ) (z d c e : K)
    (rt : ∀ i, parity (R i).val = if i.val < 5 then a else opp a)
    (ct : ∀ j, parity (C j).val = if j.val < 4 then 0 else 1)
    (rx : ∀ i, keyResidue (R i).val = z + d * (A i : K))
    (cx : ∀ j, keyResidue (C j).val = c + e * (B j : K)) :
    (c22OrderedFourierMinor q U V).rank = (bank (wave q d e) A B).rank := by
  let D (i : Fin 8) := phase q (d * (A i : K) * c)
  let E (j : Fin 8) := sign a (parity (C j).val) * phase q (z * keyResidue (C j).val)
  have hr : (Matrix.diagonal D).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => phase_ne q _
  have hc : (Matrix.diagonal E).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (sign_ne a _) (phase_ne q _)
  have eq : (c22OrderedFourierMinor q U V).submatrix R C =
      Matrix.diagonal D * bank (wave q d e) A B * Matrix.diagonal E := by
    apply Matrix.ext
    intro i j
    have ex : phase q (keyResidue (R i).val * keyResidue (C j).val) =
        D i * phase q (z * keyResidue (C j).val) * (wave q d e)^(A i*B j) := by
      unfold D
      rw [← wave_read,← phase_add,← phase_add]
      apply congrArg (phase q)
      rw [rx,cx]
      ring
    rw [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,entry,ex,rt]
    unfold bank E
    by_cases hi : i.val < 5
    · rw [ite_eq_left hi,ite_eq_left (Or.inl hi)]
      ring
    · rw [ite_eq_right hi,sign_opp,ct]
      by_cases hj : j.val < 4
      · rw [ite_eq_left hj,bit_zero,ite_eq_left (Or.inr hj)]
        ring
      · rw [ite_eq_right hj,bit_one,ite_eq_right (not_or.mpr ⟨hi,hj⟩)]
        ring
  rw [← Matrix.rank_submatrix _ R C,eq,
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hc,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hr]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
