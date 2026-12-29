module

public import Order25OrbitAffinePhysical
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Every literal function D on the two first coordinates. Interpolation
   is an exact five-point identity, including the two discarded strips
   in each direction. No chart-surjectivity premise. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- An offset function of the row and fibre coordinates over the field of five elements. -/
abbrev Surface := Five → Five → Five

theorem kernel5 : ∀ x y : Five, 1-(x-y)^4 = if x=y then 1 else 0 := by decide

/-- Extract the constant coefficient of the interpolating polynomial by evaluation at zero. -/
def constantOf (f : Lane) : Five := ∑ y : Five, f y*(1-y^4)
/-- Recover the linear coefficient of the interpolating polynomial by the weight 4y³. -/
def linearOf (f : Lane) : Five := ∑ y : Five, f y*(4*y^3)
/-- Extract the coefficients of degrees two, three and four by finite field interpolation. -/
@[expose]
def fit (f : Lane) : Triple :=
  (∑ y : Five, f y*(-6*y^2),∑ y : Five, f y*(4*y),∑ y : Five, -f y)

theorem interpolate (f : Lane) (x : Five) :
    f x = constantOf f + linearOf f*x + poly (fit f) x := by
  calc
    _ = ∑ y : Five, f y*(1-(x-y)^4) := by simp [kernel5,mul_ite]
    _ = ∑ y : Five, (f y*(1-y^4) + f y*(4*y^3)*x +
          (f y*(-6*y^2)*x^2 + f y*(4*y)*x^3 + (-f y)*x^4)) :=
      Finset.sum_congr rfl (fun y _ => by ring)
    _ = _ := by
      simp only [Finset.sum_add_distrib,constantOf,linearOf,poly,fit,Finset.sum_mul]

theorem slice (A B C : Lane) (s k : Five) :
    poly (A k,B k,C k) s =
      face (fit A,fit B,fit C) s k +
      poly (constantOf A,constantOf B,constantOf C) s +
      poly (linearOf A,linearOf B,linearOf C) s*k := by
  rw [interpolate A k,interpolate B k,interpolate C k]
  simp only [face,poly]
  ring

/-- The three nonlinear row coefficients of the offset at fibre k. -/
def block (D : Surface) (k : Five) : Triple := fit (fun s => D s k)
/-- Interpolate in both variables and keep the nine coefficients with both degrees at least two. -/
def grid (D : Surface) : Grid :=
  (fit (fun k => (block D k).1),
   fit (fun k => (block D k).2.1),
   fit (fun k => (block D k).2.2))

/-- Recover the four gauge functions that account for the discarded affine terms. -/
def edges (D : Surface) : Four :=
  let A := fun k => (block D k).1
  let B := fun k => (block D k).2.1
  let C := fun k => (block D k).2.2
  (poly (constantOf A,constantOf B,constantOf C),
   fun k => constantOf (fun s => D s k),
   poly (linearOf A,linearOf B,linearOf C),
   fun k => linearOf (fun s => D s k))

theorem surface_decomp (D : Surface) (s k : Five) :
    D s k = face (grid D) s k + strip (edges D) s k := by
  have a : D s k = (edges D).2.1 k + (edges D).2.2.2 k*s + poly (block D k) s :=
    interpolate (fun t => D t k) s
  have b : poly (block D k) s = face (grid D) s k +
      (edges D).1 s + (edges D).2.2.1 s*k :=
    slice (fun j => (block D j).1) (fun j => (block D j).2.1)
      (fun j => (block D j).2.2) s k
  rw [a,b]
  unfold strip
  ring

/-- The bilinear exponent ak + st with an arbitrary phase D(s,k). -/
@[expose]
def plain (D : Surface) : Table := fun i j => i.2*j.1+i.1*j.2+D i.1 j.1

/-- Translate inner positions by a value depending on the outer label. -/
@[expose]
def slide (L : Lane) : Equiv.Perm Site where
  toFun i := (i.1,i.2+L i.1)
  invFun i := (i.1,i.2-L i.1)
  left_inv i := by simp
  right_inv i := by simp

/-- Pull back by the two positive shears; add the two constant strips.
    Their signs correspond to A_grid as source and plain D as target. -/
def stripMove (v : Four) : Move :=
  ⟨slide v.2.2.1,slide v.2.2.2,fun i => v.1 i.1,fun j => v.2.1 j.1⟩

theorem strip_read (D : Surface) : Reads (stripMove (edges D)) (array (grid D)) (plain D) := by
  rintro ⟨s,u⟩ ⟨k,x⟩
  change u*k+s*x+D s k =
    (u+(edges D).2.2.1 s)*k+s*(x+(edges D).2.2.2 k) +
      face (grid D) s k + (edges D).1 s + (edges D).2.1 k
  rw [surface_decomp D s k]
  unfold strip
  ring

theorem plain_covered (D : Surface) : Covered (tag (plain D)) :=
  (covered_at _).mpr ⟨grid D,stripMove (edges D),strip_read D⟩

theorem transfer_covered {A B : Table} (h : Ordinary A B) :
    Covered (tag A) ↔ Covered (tag B) := by rw [(tag_eq _ _).mpr h]

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
