module

public import BHP6PackedPhysicalPencil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators

public section

namespace BHP6.SignedBase

open Complex Matrix
open scoped BigOperators ComplexConjugate
open BHP6.Dita BHP6.Dita.RawChart

/-- Identify the six numerical indices with the sites of the Diţă family. -/
private noncomputable def sites : Fin 6 ≃ Site where
  toFun := site
  invFun := six 0 1 2 3 4 5
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

private theorem apart (p : Fin 15) : (pair p).1 ≠ (pair p).2 := by
  fin_cases p <;> decide

/-- Read the 25 non-anchor entries without any gauge change. -/
@[expose] noncomputable def restrict25 : Matrix Site Site ℝ →ₗ[ℝ] (Fin 25 → ℝ) where
  toFun X s :=
    let (h,j) := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).symm s
    X (site h.succ) (site j.succ)
  map_add' X Y := by
    funext s
    obtain ⟨⟨h,j⟩, rfl⟩ := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).surjective s
    simp only [Equiv.symm_apply_apply, Pi.add_apply, Matrix.add_apply]
  map_smul' t X := by
    funext s
    obtain ⟨⟨h,j⟩, rfl⟩ := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).surjective s
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]

theorem restrict25_apply (X : Matrix Site Site ℝ) (h j : Fin 5) :
    restrict25 X (finProdFinEquiv (h,j)) = X (site h.succ) (site j.succ) := by
  simp [restrict25]

theorem restrict25_injective {c : ℂ} {X Y : Matrix Site Site ℝ}
    (hx : X ∈ velocities ofRealHom c) (hy : Y ∈ velocities ofRealHom c)
    (h : restrict25 X = restrict25 Y) : X = Y := by
  apply Matrix.ext
  intro a b
  obtain ⟨i,rfl⟩ := sites.surjective a
  obtain ⟨j,rfl⟩ := sites.surjective b
  cases i using Fin.cases with
  | zero => exact (hx.2.1 _).trans (hy.2.1 _).symm
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (hx.2.2 _).trans (hy.2.2 _).symm
    | succ j =>
      have e := congrFun h (finProdFinEquiv (i,j))
      rw [restrict25_apply, restrict25_apply] at e
      exact e

/-- Select the real component at index zero and the imaginary component at index one. -/
private noncomputable def component (d : Fin 2) (z : ℂ) : ℝ :=
  if d = 0 then z.re else z.im

private theorem split_product (d : Fin 2) (w : ℂ) (x y : ℝ) :
    component d (w * (ofRealHom x - ofRealHom y)) = component d w * (x-y) := by
  by_cases hd : d = 0 <;> simp [component, hd, Complex.mul_re, Complex.mul_im]

private theorem local_term (u v : ℝ) (p : Fin 15) (d : Fin 2) (h j : Fin 5)
    (X : Matrix Site Site ℝ) :
    physical u v (finProdFinEquiv (p,d)) (finProdFinEquiv (h,j)) *
        restrict25 X (finProdFinEquiv (h,j)) =
      component d (board ⟨u,v⟩ (site (pair p).1) (site j.succ) *
        conj (board ⟨u,v⟩ (site (pair p).2) (site j.succ))) *
        ((if h.succ = (pair p).1 then X (site h.succ) (site j.succ) else 0) -
         (if h.succ = (pair p).2 then X (site h.succ) (site j.succ) else 0)) := by
  rw [restrict25_apply]
  simp only [physical, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases ha : h.succ = (pair p).1
  · have hb : h.succ ≠ (pair p).2 := fun e => apart p (ha.symm.trans e)
    simp only [ite_eq_left ha, ite_eq_right hb, sub_zero, component]
  · simp only [ite_eq_right ha]
    by_cases hb : h.succ = (pair p).2 <;> by_cases hd : d = 0 <;>
      simp [hb, hd, component] <;> ring

private theorem pick (X : Matrix Site Site ℝ) (hr : ∀ j, X .o j = 0)
    (i : Fin 6) (j : Fin 5) :
    (∑ h : Fin 5, if h.succ = i then X (site h.succ) (site j.succ) else 0) =
      X (site i) (site j.succ) := by
  cases i using Fin.cases with
  | zero =>
    have h0 : site 0 = .o := rfl
    simp [h0, hr]
  | succ k => simp

/-- Each ordered physical velocity yields a kernel vector for the literal
split matrix. The terms in the omitted column vanish by dephasing, as
do the unrepresented parts of pairs involving the anchor row. -/
theorem restrict25_ker (u v : ℝ) {X : Matrix Site Site ℝ}
    (hx : X ∈ velocities ofRealHom ⟨u,v⟩) :
    restrict25 X ∈ (physical u v).mulVecLin.ker := by
  apply LinearMap.mem_ker.mpr
  funext r
  obtain ⟨⟨p,d⟩, rfl⟩ := (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).surjective r
  let a := site (pair p).1
  let b := site (pair p).2
  let f (j : Site) := board ⟨u,v⟩ a j * conj (board ⟨u,v⟩ b j) *
    (ofRealHom (X a j) - ofRealHom (X b j))
  have ne : a ≠ b := fun e => apart p (sites.injective e)
  have eq : ∑ j : Site, f j = 0 := hx.1 a b ne
  rw [← sites.sum_comp f, Fin.sum_univ_succ] at eq
  have e0 : f (sites 0) = 0 := by
    change f Site.o = 0
    simp [f, hx.2.2]
  rw [e0, zero_add] at eq
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    ← (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).sum_comp, Fintype.sum_prod_type_right]
  calc
    _ = ∑ j : Fin 5, component d (f (sites j.succ)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [local_term]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, pick X hx.2.1, pick X hx.2.1]
      exact (split_product d _ _ _).symm
    _ = 0 := by
      have h := congrArg (component d) eq
      by_cases hd : d = 0 <;> simpa [component, hd] using h

end BHP6.SignedBase
