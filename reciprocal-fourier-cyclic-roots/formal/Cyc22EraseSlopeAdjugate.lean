module

public import Cyc22EraseSlopeRegular

public section

/- Use the row convention: z=−bᵀ adj(M) where M is the
   transposed derivative table. Hence zM=−det(M)bᵀ over Poly,
   not merely after evaluation on the residue point. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Matrix whose rows are all equal to the given vector. -/
abbrev repeatedRow (b : Tag → Poly) : Matrix Tag Tag Poly :=
  Matrix.of fun _ j => b j

/-- Negative entry of the repeated row multiplied by the adjugate. -/
@[expose] def correction (M : Matrix Tag Tag Poly) (b : Tag → Poly) (i : Tag) : Poly :=
  -((repeatedRow b * M.adjugate) (.inl ()) i)

theorem cofactor (M : Matrix Tag Tag Poly) (b : Tag → Poly) (j : Tag) :
    M.det * b j + (∑ i, correction M b i * M i j) = 0 := by
  let r : Tag := .inl ()
  have y : ((repeatedRow b * M.adjugate) * M) r j = M.det * b j := by
    rw [mul_assoc,Matrix.adjugate_mul,Matrix.mul_apply]
    calc
      _ = M.det * (repeatedRow b * (1 : Matrix Tag Tag Poly)) r j := by
        rw [Matrix.mul_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change b i * (M.det * (1 : Matrix Tag Tag Poly) i j) =
          M.det * (b i * (1 : Matrix Tag Tag Poly) i j)
        exact mul_left_comm _ _ _
      _ = _ := by rw [mul_one]; rfl
  rw [Matrix.mul_apply] at y
  change M.det * b j + (∑ i, -((repeatedRow b*M.adjugate) r i) * M i j) = 0
  simp only [neg_mul,Finset.sum_neg_distrib,y,add_neg_cancel]

namespace Partials

variable (p : Partials) (c : Choice q k h w)

/-- Adjugate corrections to the base derivatives of the trimmed equations. -/
abbrev coeffs := correction (p.table c) (p.baseColumn c)
/-- Derivation combining the determinant and adjugate corrections. -/
abbrev fieldOp := p.blend (p.table c).det (p.coeffs c)

theorem kills (j : Tag) : p.fieldOp c (trimmed c j) = 0 := by
  rw [fieldOp,p.applied]
  exact cofactor (p.table c) (p.baseColumn c) j

/-- Evaluation of the determinant-weighted derivation at the marked point. -/
@[expose] def fieldProbe : Probe c :=
  p.probeAt c (p.table c).det (p.coeffs c) (fun i => by
    change pt q h w (p.fieldOp c (trimmed c i)) = 0
    rw [p.kills,map_zero])

theorem field_base (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) : (p.fieldProbe c).d vs ≠ 0 := by
  change pt q h w (p.blend (p.table c).det (p.coeffs c) vs) ≠ 0
  rw [p.read_base]
  exact p.base_nonzero c m hq data

/-- Tangent constructed from the determinant-weighted partial derivatives. -/
@[expose] def tangent (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (b : charge c ≠ 0) : Tangent c where
  D := p.fieldOp c
  product := p.law (p.table c).det (p.coeffs c)
  kills := p.kills c
  slope := (p.fieldProbe c).moves m hq data b (p.field_base c m hq data)

include p in
theorem survives (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (b : charge c ≠ 0) :
    ∃ f : special c →ₐ[ℂ] ℂ, Site c f :=
  (p.tangent c m hq data b).exists_site m hq

end Partials

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
