module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators

/-- Keep both actual mask subtypes, in row-then-column order. -/
@[expose] def c22OrbitRect (A : Matrix (Fin 22) (Fin 22) ℂ)
    (V U : Finset (Fin 22)) : Matrix (↥V) (↥U) ℂ :=
  A.submatrix Subtype.val Subtype.val

private noncomputable def c22OrbitPad (U : Finset (Fin 22)) :
    (↥U → ℂ) →ₗ[ℂ] (Fin 22 → ℂ) where
  toFun x i := if h : i ∈ U then x ⟨i,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ U <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ U <;> simp [hi]

private noncomputable def c22OrbitCut (U : Finset (Fin 22)) :
    (Fin 22 → ℂ) →ₗ[ℂ] (↥U → ℂ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem c22Orbit_pad_site (U : Finset (Fin 22)) (x : ↥U → ℂ) (i : ↥U) :
    c22OrbitPad U x i.val = x i := by
  simp [c22OrbitPad, i.property]

private theorem c22Orbit_pad_cut (V : Finset (Fin 22)) (x : Fin 22 → ℂ)
    (h : ∀ i ∈ V, x i = 0) :
    c22OrbitPad Vᶜ (c22OrbitCut Vᶜ x) = x := by
  funext i
  by_cases hi : i ∈ V
  · simp [c22OrbitPad, c22OrbitCut, hi, h i hi]
  · simp [c22OrbitPad, c22OrbitCut, hi]

private theorem c22Orbit_pad_mul (A : Matrix (Fin 22) (Fin 22) ℂ)
    (V U : Finset (Fin 22)) (x : ↥U → ℂ) (i : ↥V) :
    A.mulVec (c22OrbitPad U x) i.val = (c22OrbitRect A V U).mulVec x i := by
  let f := fun j => A i.val j * c22OrbitPad U x j
  calc
    _ = ∑ j ∈ U, f j := by
      change (∑ j : Fin 22, f j) = _
      symm
      refine Finset.sum_subset (Finset.subset_univ U) fun j _ hj => ?_
      simp [f, c22OrbitPad, hj]
    _ = ∑ j : ↥U, f j.val := (Finset.sum_coe_sort (f := f) (s := U)).symm
    _ = (c22OrbitRect A V U).mulVec x i := by
      change _ = ∑ j : ↥U, A i.val j.val * x j
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun z => A i.val j.val * z) (c22Orbit_pad_site U x j)

private theorem c22Orbit_kernel_le (A B : Matrix (Fin 22) (Fin 22) ℂ)
    (hBA : B * A = (22 : ℂ) • (1 : Matrix (Fin 22) (Fin 22) ℂ))
    (U V : Finset (Fin 22)) :
    Module.finrank ℂ (LinearMap.ker (c22OrbitRect A V U).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.ker (c22OrbitRect B Uᶜ Vᶜ).mulVecLin) := by
  let L := LinearMap.ker (c22OrbitRect A V U).mulVecLin
  let K := LinearMap.ker (c22OrbitRect B Uᶜ Vᶜ).mulVecLin
  let R := (c22OrbitCut Vᶜ).comp (A.mulVecLin.comp ((c22OrbitPad U).comp L.subtype))
  have hrec (x : ↥L) :
      B.mulVec (c22OrbitPad Vᶜ (R x)) = (22 : ℂ) • c22OrbitPad U x.val := by
    have hx : (c22OrbitRect A V U).mulVec x.val = 0 :=
      LinearMap.mem_ker.mp x.property
    have hv : ∀ i ∈ V, A.mulVec (c22OrbitPad U x.val) i = 0 := by
      intro i hi
      exact (c22Orbit_pad_mul A V U x.val ⟨i,hi⟩).trans (congrFun hx ⟨i,hi⟩)
    change B.mulVec (c22OrbitPad Vᶜ
      (c22OrbitCut Vᶜ (A.mulVec (c22OrbitPad U x.val)))) = _
    rw [c22Orbit_pad_cut V _ hv, Matrix.mulVec_mulVec, hBA,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hK (x : ↥L) : R x ∈ K := by
    apply LinearMap.mem_ker.mpr
    funext i
    change (c22OrbitRect B Uᶜ Vᶜ).mulVec (R x) i = 0
    rw [← c22Orbit_pad_mul B Uᶜ Vᶜ (R x) i, hrec]
    have hi : i.val ∉ U := Finset.mem_compl.mp i.property
    simp [c22OrbitPad, hi]
  let f := R.codRestrict K hK
  have hinj : Function.Injective f := by
    intro x y he
    have hr : R x = R y := congrArg Subtype.val he
    have hv : (22 : ℂ) • c22OrbitPad U x.val = (22 : ℂ) • c22OrbitPad U y.val := by
      rw [← hrec x, hr, hrec y]
    apply Subtype.ext
    funext i
    have hi := congrFun hv i.val
    apply mul_left_cancel₀ (by norm_num : (22 : ℂ) ≠ 0)
    simpa only [Pi.smul_apply, smul_eq_mul, c22Orbit_pad_site] using hi
  exact LinearMap.finrank_le_finrank_of_injective hinj

private theorem c22Orbit_nullity (V U : Finset (Fin 22)) (A : Matrix (↥V) (↥U) ℂ) :
    (U.card : ℤ) - (A.rank : ℤ) = (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℤ) := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe, Matrix.finrank_range_mulVecLin] at h
  rw [← h, Nat.cast_add, add_sub_cancel_left]

/-- Complementary nullity on the exact ordered masks. There is no
full-rank, nonempty-mask, parity or bounded-width assumption. -/
theorem c22Orbit_complementary_nullities (A B : Matrix (Fin 22) (Fin 22) ℂ)
    (hBA : B * A = (22 : ℂ) • (1 : Matrix (Fin 22) (Fin 22) ℂ))
    (hAB : A * B = (22 : ℂ) • (1 : Matrix (Fin 22) (Fin 22) ℂ))
    (U V : Finset (Fin 22)) :
    (U.card : ℤ) - ((c22OrbitRect A V U).rank : ℤ) =
      ((Vᶜ).card : ℤ) - ((c22OrbitRect B Uᶜ Vᶜ).rank : ℤ) := by
  rw [c22Orbit_nullity, c22Orbit_nullity]
  have he := c22Orbit_kernel_le B A hAB Vᶜ Uᶜ
  rw [show Uᶜᶜ = U from compl_compl U, show Vᶜᶜ = V from compl_compl V] at he
  exact congrArg (fun z : ℕ => (z : ℤ)) (le_antisymm (c22Orbit_kernel_le A B hBA U V) he)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
