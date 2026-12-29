module

public import Cyc22BandSevenMajorityFiveSplit
public import Cyc22BandEight64FullSignedCompression

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64.FullSigned (detFive detFive_eq)

local notation "L₃" => ZMod 30097

/-- Seven-by-seven matrix for the majority-five projection. -/
abbrev ProjectionMatrix := Matrix (Fin 7) (Fin 7) L₃
/-- Five projected values per residue in the seven-site case. -/
abbrev ProjectionRows := F₁₁ → Fin 5 → L₃

/-- Long word projected onto one of five major coordinates. -/
@[expose] def projectedLong (k : Fin 35) (T : ProjectionMatrix) (x : F₁₁) (j : Fin 5) :
    L₃ := ∑ l : Fin 7,longWord k x l * T l (j.castAdd 2)

/-- Projection of the two-row word at a chosen column. -/
@[expose] def projectedShort (k : Fin 35) (T : ProjectionMatrix) (i : Fin 2) (j : Fin 7) :
    L₃ := ∑ l : Fin 7,shortWord k i l * T l j

/-- Five projected rows from the majority-five long tuple. -/
@[expose] def smallBank (J : ProjectionRows) (r : Fin 462) :
    Matrix (Fin 5) (Fin 5) L₃ :=
  fun i j => J (longValues r i : F₁₁) j

/-- Right multiplication puts the two signed dyad equations in
the form [0 I]. If the starting determinant vanishes, so does the
projected five-minor. Invertibility of T is not assumed or needed. -/
theorem project_zero (k : Fin 35) (r : Fin 462) (T : ProjectionMatrix)
    (J : ProjectionRows) (hl : ∀ x j, projectedLong k T x j = J x j)
    (hs : ∀ (i : Fin 2) (j : Fin 5), projectedShort k T i (Fin.castAdd 2 j) = 0)
    (hi : ∀ i j : Fin 2, projectedShort k T i (Fin.natAdd 5 j) = if i = j then 1 else 0)
    (hz : (bank (24530 : L₃) (rowExponents r) (columns k)).det = 0) :
    (smallBank J r).det = 0 := by
  let A := bank (24530 : L₃) (rowExponents r) (columns k)
  let e : Fin 5 ⊕ Fin 2 ≃ Fin 7 := finSumFinEquiv
  let B : Matrix (Fin 5) (Fin 2) L₃ :=
    fun i j => (A*T) (i.castAdd 2) (Fin.natAdd 5 j)
  have h : (A*T).submatrix e e = Matrix.fromBlocks (smallBank J r) B 0 1 := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · change (A*T) (i.castAdd 2) (j.castAdd 2) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₁₁]
      simpa only [A,bank_long,smallBank,projectedLong] using hl (longValues r i : F₁₁) j
    · rfl
    · change (A*T) (Fin.natAdd 5 i) (j.castAdd 2) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      simpa only [A,bank_short,projectedShort] using hs i j
    · change (A*T) (Fin.natAdd 5 i) (Fin.natAdd 5 j) = _
      rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
      simpa only [A,bank_short,projectedShort] using hi i j
  have z : (A*T).det = 0 := by rw [Matrix.det_mul,show A.det = 0 from hz,zero_mul]
  rw [← Matrix.det_submatrix_equiv_self e,h,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one] at z
  exact z

theorem reject_by_projection (k : Fin 35) (T : ProjectionMatrix)
    (J : ProjectionRows)
    (hl : ∀ x j, projectedLong k T x j = J x j)
    (hs : ∀ (i : Fin 2) (j : Fin 5), projectedShort k T i (Fin.castAdd 2 j) = 0)
    (hi : ∀ i j : Fin 2, projectedShort k T i (Fin.natAdd 5 j) = if i = j then 1 else 0)
    (hc : ∀ r : Fin 462, detFive (smallBank J r) = 0 → Has k r)
    (r : Fin 462)
    (hz : (bank (24530 : L₃) (rowExponents r) (columns k)).det = 0) :
    Has k r :=
  hc r ((detFive_eq _).trans (project_zero k r T J hl hs hi hz))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
