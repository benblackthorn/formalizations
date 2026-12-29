module

public import BHT4CyclicDimension
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

public section

/- The second new direction is a bracket, not a chosen group rotation.
   One off-diagonal entry sees Y and a nonzero imaginary multiple of Y.
   All restrictions, multiplications and reads use the very same frame. -/
namespace BHT4Block.Physical.Frame

open BHT4Block.Velocity BHP3Rect.Spectrum BHP3Rect.Spectrum.Listed

private theorem independent_pair {y z : ℂ} {w : ℝ}
    (link : z = ((w : ℂ) * Complex.I) * y) (nz : z ≠ 0)
    (r s : ℝ) (e : r • y + s • z = 0) : r = 0 ∧ s = 0 := by
  have yn : y ≠ 0 := by
    intro h
    exact nz (by rw [link,h,mul_zero])
  have wn : w ≠ 0 := by
    intro h
    exact nz (by rw [link,h,Complex.ofReal_zero,zero_mul,zero_mul])
  have mul : ((r : ℂ) + (s : ℂ) * ((w : ℂ) * Complex.I)) * y = 0 := by
    rw [add_mul, mul_assoc (s : ℂ), ← link]
    simpa only [Complex.real_smul] using e
  have zero := (mul_eq_zero.mp mul).resolve_right yn
  have re : r = 0 := by
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,
      Complex.mul_I_re,Complex.I_re,Complex.ofReal_im,neg_zero,mul_zero,add_zero,Complex.zero_re]
      using congrArg Complex.re zero
  have im : s * w = 0 := by
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,
      Complex.mul_I_im,Complex.I_im,mul_one,Complex.ofReal_re,zero_add,Complex.zero_im]
      using congrArg Complex.im zero
  exact ⟨re,(mul_eq_zero.mp im).resolve_right wn⟩

variable {a : Full} (D : Frame a)

theorem witness_entry {X Y : Space} (hx : X ∈ germs (cyclic a))
    (bad : X*Y - Y*X ≠ 0) :
    ∃ (i j : Pack) (w : ℝ), i ≠ j ∧ D.box (X*Y - Y*X) i j ≠ 0 ∧
      D.box (X*Y - Y*X) i j = ((w : ℂ) * Complex.I) * D.box Y i j := by
  have hit : ∃ i j : Pack, D.box (X*Y - Y*X) i j ≠ 0 := by
    by_contra miss
    apply bad
    apply D.box_injective
    rw [map_zero]
    apply Matrix.ext
    intro i j
    change D.box (X*Y - Y*X) i j = 0
    by_contra nz
    exact miss ⟨i,j,nz⟩
  obtain ⟨i,j,nz⟩ := hit
  let v (k : Pack) := speed (D.readFour X) (project (addressOf k))
  have link : D.box (X*Y - Y*X) i j =
      (((v i - v j : ℝ) : ℂ) * Complex.I) * D.box Y i j := by
    rw [map_sub,D.box_mul,D.box_mul,D.diagonal_velocity hx]
    change (Matrix.diagonal (frequency (D.readFour X)) * D.box Y) i j -
        (D.box Y * Matrix.diagonal (frequency (D.readFour X))) i j = _
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub,
      sub_mul,sub_mul,mul_comm (D.box Y i j)]; rfl
  refine ⟨i,j,v i - v j,?_,nz,link⟩
  intro ij
  apply nz
  rw [link,ij,sub_self,Complex.ofReal_zero,zero_mul,zero_mul]

/-- Add a linear combination of two more tangent vectors to a cyclic tangent direction. -/
private noncomputable def appendPair {H : Subgroup Full} {Y Z : Space}
    (le : germs (cyclic a) ≤ germs H) (hy : Y ∈ germs H) (hz : Z ∈ germs H) :
    (germs (cyclic a) × ℝ × ℝ) →ₗ[ℝ] germs H where
  toFun x := ⟨x.1.val + (x.2.1 • Y + x.2.2 • Z),
    (germs H).add_mem (le x.1.property) ((germs H).add_mem
      ((germs H).smul_mem _ hy) ((germs H).smul_mem _ hz))⟩
  map_add' x y := by
    apply Subtype.ext
    change (x.1.val + y.1.val) + ((x.2.1 + y.2.1) • Y + (x.2.2 + y.2.2) • Z) =
      (x.1.val + (x.2.1 • Y + x.2.2 • Z)) + (y.1.val + (y.2.1 • Y + y.2.2 • Z))
    rw [add_smul,add_smul]
    ac_rfl
  map_smul' r x := by
    apply Subtype.ext
    change r • x.1.val + ((r*x.2.1) • Y + (r*x.2.2) • Z) =
      r • (x.1.val + (x.2.1 • Y + x.2.2 • Z))
    rw [smul_add,smul_add,smul_smul,smul_smul]

include D in
theorem plus_two {H : Subgroup Full} {X Y : Space}
    (le : germs (cyclic a) ≤ germs H) (hx : X ∈ germs (cyclic a)) (hy : Y ∈ germs H)
    (bad : X*Y - Y*X ≠ 0) : 6 ≤ Module.finrank ℝ (germs H) := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  let Z := X*Y - Y*X
  have hz : Z ∈ germs H := bracket_mem (le hx) hy
  obtain ⟨i,j,w,ij,nz,link⟩ := D.witness_entry hx bad
  let f := appendPair le hy hz
  have kernel (x : germs (cyclic a) × ℝ × ℝ) (h : f x = 0) : x = 0 := by
    have base : x.1.val + (x.2.1 • Y + x.2.2 • Z) = 0 :=
      congrArg (fun u : germs H => u.val) h
    have off : D.box x.1.val i j = 0 := by
      rw [D.diagonal_velocity x.1.property, Matrix.diagonal_apply_ne _ ij]
    have e := congrArg D.box base
    rw [map_add,map_add,map_smul,map_smul,map_zero] at e
    have slot := congrArg (fun M : Matrix Pack Pack ℂ => M i j) e
    change D.box x.1.val i j +
      (x.2.1 • D.box Y i j + x.2.2 • D.box Z i j) = 0 at slot
    rw [off,zero_add] at slot
    obtain ⟨r,s⟩ := independent_pair link nz x.2.1 x.2.2 slot
    rw [r,s,zero_smul,zero_smul,add_zero,add_zero] at base
    exact Prod.ext (Subtype.ext base) (Prod.ext r s)
  have inj : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply kernel
    rw [map_sub,h,sub_self]
  have dim := LinearMap.finrank_le_finrank_of_injective (f := f) inj
  rw [Module.finrank_prod,D.cyclic_finrank,Module.finrank_prod,
    CommSemiring.finrank_self] at dim
  exact dim

end BHT4Block.Physical.Frame
