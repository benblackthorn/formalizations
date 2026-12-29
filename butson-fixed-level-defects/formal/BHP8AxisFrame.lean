module

public import BHP8AxisGram

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- The synthesis has an explicit Gram inverse; onto follows from the
   projector traces, not from a supplied span or a classification theorem. -/
noncomputable section

namespace Butson.EightMoment.Rotation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K R W J : Mat ι} {c t : ℂ}

/-- Combine three vectors on the first axis into one vector of the full rotation block. -/
@[expose] def assemble (p : Gram K R W J c t) : Triple R →ₗ[ℂ] block K where
  toFun x := ⟨mix R W J x.1.val x.2.1.val x.2.2.val,by
    change K.mulVec (mix R W J _ _ _) = _
    simp only [mix,Matrix.mulVec_add,Matrix.mulVec_mulVec,p.kr,p.kw,p.kj]⟩
  map_add' x y := by
    apply Subtype.ext
    change mix R W J (x.1.val+y.1.val) (x.2.1.val+y.2.1.val) (x.2.2.val+y.2.2.val) =
      mix R W J x.1.val x.2.1.val x.2.2.val + mix R W J y.1.val y.2.1.val y.2.2.val
    funext i
    simp only [mix,Matrix.mulVec_add,Pi.add_apply]
    ring
  map_smul' a x := by
    apply Subtype.ext
    change mix R W J (a • x.1.val) (a • x.2.1.val) (a • x.2.2.val) =
      a • mix R W J x.1.val x.2.1.val x.2.2.val
    simp only [mix,Matrix.mulVec_smul,smul_add]

/-- Recover the three coordinates by inverting the two-axis Gram matrix and transverse scale. -/
@[expose] def extract (R W J : Mat ι) (c t : ℂ) (v : Vec ι) : Vec ι × Vec ι × Vec ι :=
  ((1-t^2)⁻¹ • (R.mulVec v - t • W.conjTranspose.mulVec v),
   (1-t^2)⁻¹ • (W.conjTranspose.mulVec v - t • R.mulVec v),
   (area c t)⁻¹ • J.conjTranspose.mulVec v)

omit [Fintype ι] [DecidableEq ι] in
private theorem peel (ht : 1-t^2 ≠ 0) (x y : Vec ι) :
    (1-t^2)⁻¹ • ((x+t • y) - t • (t • x+y)) = x := by
  have e : (x+t • y) - t • (t • x+y) = (1-t^2) • x := by
    funext i
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [e,smul_smul,inv_mul_cancel₀ ht,one_smul]

theorem extract_assemble (p : Gram K R W J c t) (h : Proper c t) (x : Triple R) :
    extract R W J c t (assemble p x).val = (x.1.val,x.2.1.val,x.2.2.val) := by
  have e := read_gram p h x.1 x.2.1 x.2.2
  change extract R W J c t (mix R W J x.1.val x.2.1.val x.2.2.val) = _
  unfold extract
  rw [e.1,e.2.1,e.2.2]
  refine Prod.ext (peel h.det _ _) (Prod.ext ?_ ?_)
  · change (1-t^2)⁻¹ • (t • x.1.val+x.2.1.val - t • (x.1.val+t • x.2.1.val)) = _
    rw [add_comm (t • x.1.val),add_comm x.1.val]
    exact peel h.det _ _
  · change (area c t)⁻¹ • (area c t • x.2.2.val) = _
    rw [smul_smul,inv_mul_cancel₀ h.vol,one_smul]

theorem assemble_inj (p : Gram K R W J c t) (h : Proper c t) :
    Function.Injective (assemble p) := by
  intro x y eq
  have e := congrArg (fun v : block K => extract R W J c t v.val) eq
  change extract R W J c t (assemble p x).val = extract R W J c t (assemble p y).val at e
  rw [extract_assemble p h,extract_assemble p h] at e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (Prod.ext (Subtype.ext (congrArg (fun v => v.2.1) e))
      (Subtype.ext (congrArg (fun v => v.2.2) e)))

theorem assemble_onto (p : Gram K R W J c t) (h : Proper c t) :
    Function.Surjective (assemble p) := by
  have d : Module.finrank ℂ (Triple R) = Module.finrank ℂ (block K) := by
    change Module.finrank ℂ (↥(block R) × ↥(block R) × ↥(block R)) = _
    rw [Module.finrank_prod,Module.finrank_prod,
      p.pole.dimension,p.whole.dimension]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp (assemble_inj p h)

/-- Linear equivalence identifying the rotation block with three copies of its first axis. -/
@[expose] def frame (p : Gram K R W J c t) (h : Proper c t) : Triple R ≃ₗ[ℂ] block K where
  toFun := assemble p
  invFun v := Classical.choose (assemble_onto p h v)
  left_inv x := assemble_inj p h (Classical.choose_spec (assemble_onto p h (assemble p x)))
  right_inv v := Classical.choose_spec (assemble_onto p h v)
  map_add' := map_add (assemble p)
  map_smul' := map_smul (assemble p)

theorem read_back (p : Gram K R W J c t) (h : Proper c t) (v : block K) :
    let x := (frame p h).symm v
    extract R W J c t v.val = (x.1.val,x.2.1.val,x.2.2.val) := by
  have e : assemble p ((frame p h).symm v) = v := (frame p h).apply_symm_apply v
  exact (congrArg (fun w : block K => extract R W J c t w.val) e.symm).trans
    (extract_assemble p h ((frame p h).symm v))

end Butson.EightMoment.Rotation
