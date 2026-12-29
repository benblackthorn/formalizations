module

public import BHP9GridProbes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

public section

/- Entrywise first-order rules avoid a choice of a normed matrix algebra. -/
noncomputable section
namespace BHP9.Packing

/-- Strict derivative at zero given by the indicated real-linear map into the complex numbers. -/
@[expose] def Jet (f D : Chart → ℂ) : Prop :=
  ∃ L : Chart →L[ℝ] ℂ, HasStrictFDerivAt f L 0 ∧ ∀ v, L v = D v

namespace Jet

theorem constant (z : ℂ) : Jet (fun _ => z) (fun _ => 0) :=
  ⟨0, hasStrictFDerivAt_const z (0 : Chart), fun _ => rfl⟩

variable {f g D E : Chart → ℂ}

theorem plus (a : Jet f D) (b : Jet g E) :
    Jet (fun v => f v + g v) (fun v => D v + E v) := by
  obtain ⟨L,hL,h⟩ := a
  obtain ⟨R,hR,k⟩ := b
  refine ⟨L+R,hL.add hR,fun v => ?_⟩
  change L v + R v = _
  rw [h,k]

theorem product (a : Jet f D) (b : Jet g E) :
    Jet (fun v => f v * g v) (fun v => f 0 * E v + g 0 * D v) := by
  obtain ⟨L,hL,h⟩ := a
  obtain ⟨R,hR,k⟩ := b
  refine ⟨f 0 • R + g 0 • L,hL.mul hR,fun v => ?_⟩
  change f 0 * R v + g 0 * L v = _
  rw [h,k]

theorem sum {ι : Type} (F D : ι → Chart → ℂ) (h : ∀ i, Jet (F i) (D i))
    (s : Finset ι) : Jet (fun v => ∑ i ∈ s, F i v) (fun v => ∑ i ∈ s, D i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact plus (h i) ih

theorem slot {f : ℝ → ℂ} {z : ℂ} (h : HasStrictDerivAt f z 0) (i : Fin 15) :
    Jet (fun v => f (v i)) (fun v => v i • z) := by
  have a : HasStrictFDerivAt (fun v : Chart => v i)
      (ContinuousLinearMap.proj i : Chart →L[ℝ] ℝ) 0 :=
    hasStrictFDerivAt_apply i (0 : Chart)
  have b := hasStrictDerivAt_iff_hasStrictFDerivAt.mp h
  refine ⟨_, b.comp (0 : Chart) a, fun v => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem identity_product (X Y : Chart → Matrix J J ℂ)
    (D E : J → J → Chart → ℂ) (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (hx : ∀ i j, Jet (fun v => X v i j) (D i j))
    (hy : ∀ i j, Jet (fun v => Y v i j) (E i j)) (i j : J) :
    Jet (fun v => (X v * Y v) i j) (fun v => D i j v + E i j v) := by
  let P := fun k v => X v i k * Y v k j
  let Q := fun k v => X 0 i k * E k j v + Y 0 k j * D i k v
  have eq (v : Chart) : (∑ k, Q k v) = D i j v + E i j v := by
    let u : Matrix J J ℂ := Matrix.of fun a b => D a b v
    let w : Matrix J J ℂ := Matrix.of fun a b => E a b v
    calc
      _ = (X 0 * w) i j + (u * Y 0) i j := by
        unfold Q
        rw [Finset.sum_add_distrib, Matrix.mul_apply, Matrix.mul_apply]
        exact congrArg (fun z => (∑ k, X 0 i k * E k j v) + z)
          (Finset.sum_congr rfl (fun k _ => mul_comm (Y 0 k j) (D i k v)))
      _ = _ := by
        rw [x0,y0,one_mul,mul_one]
        exact add_comm (E i j v) (D i j v)
  have z := sum P Q (fun k => product (hx i k) (hy k j)) Finset.univ
  rw [show (fun v => ∑ k, Q k v) = (fun v => D i j v + E i j v) from funext eq] at z
  simpa only [Matrix.mul_apply, P] using z

end Jet
end BHP9.Packing
end
