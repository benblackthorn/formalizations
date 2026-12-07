/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CountingRealizations
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A few rows determine every realization

For a Gram matrix `G : ZMat d d` with a realization at `n` columns,
`exists_injective_gram_rows` gives `r ≤ min(n, d)` distinct rows on which the restriction of
a realization is injective on the whole set of realizations. The rows are chosen as a basis
of the row span of one realization over `ℚ`; all realizations have Gram matrix `G`, so their
rows satisfy the same linear relations, and the chosen rows determine the others.
`ncard_le_principal_realizations` then bounds the number of realizations of `G` by that of
its principal submatrix on those rows.
-/

public section


namespace HadamardCount.Listing
open Matrix

private def rat {d n : ℕ} (A : ZMat d n) : Matrix (Fin d) (Fin n) ℚ :=
  A.map (Int.castRingHom ℚ)

private theorem rat_gram {d n : ℕ} {A : ZMat d n} {G : ZMat d d} (hA : rowGram A=G) :
    rat A*(rat A).transpose = rat G := by
  subst G
  ext i j
  simp [rat,rowGram,Matrix.mul_apply,Matrix.transpose_apply]

private def rankSource {d n : ℕ} (A : ZMat d n) : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  (rat A).transpose.mulVecLin

private theorem rankSource_unit {d n : ℕ} (A : ZMat d n) (i : Fin d) :
    rankSource A (Pi.single i 1) = rat A i := by
  change (rat A).transpose *ᵥ Pi.single i 1 = _
  rw [Matrix.mulVec_single_one]
  rfl

private theorem ker_eq_gram {d n : ℕ} {A : ZMat d n} {G : ZMat d d} (h : rowGram A=G) :
    LinearMap.ker (rankSource A) = LinearMap.ker (rat G).mulVecLin := by
  have H := Matrix.ker_mulVecLin_transpose_mul_self (rat A).transpose
  rw [Matrix.transpose_transpose,rat_gram h] at H
  exact H.symm

private theorem recovery {u v a : ℕ} (F X Y : (Fin u → ℚ) →ₗ[ℚ] (Fin v → ℚ))
    (hX : LinearMap.ker F ≤ LinearMap.ker X) (hY : LinearMap.ker F ≤ LinearMap.ker Y)
    (b : Fin a → (Fin u → ℚ)) (hxy : ∀ i, X (b i)=Y (b i)) (x : Fin u → ℚ)
    (hx : F x ∈ Submodule.span ℚ (Set.range fun i => F (b i))) : X x=Y x := by
  have hm : F x ∈ (Submodule.span ℚ (Set.range b)).map F := by
    rw [Submodule.map_span,←Set.range_comp]
    exact hx
  obtain ⟨y,hy,hey⟩ := hm
  have hk : x-y ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker,map_sub,hey,sub_self]
  have ex : X x=X y := sub_eq_zero.mp (by simpa only [LinearMap.mem_ker,map_sub] using hX hk)
  have ey : Y x=Y y := sub_eq_zero.mp (by simpa only [LinearMap.mem_ker,map_sub] using hY hk)
  have same : Set.EqOn X Y (Set.range b) := by rintro _ ⟨i,rfl⟩; exact hxy i
  exact ex.trans ((LinearMap.eqOn_span same hy).trans ey.symm)

theorem rowGram_submatrix_rows {d n r : ℕ} (A : ZMat d n) (e : Fin r → Fin d) :
    rowGram (A.submatrix e id) = (rowGram A).submatrix e e := by
  ext i j
  simp [rowGram,Matrix.mul_apply,Matrix.transpose_apply]

theorem exists_injective_gram_rows {d n : ℕ} (G : ZMat d d) (hG : (realizations d n G).Nonempty) :
    ∃ r : ℕ, r≤n ∧ r≤d ∧ ∃ e : Fin r → Fin d, Function.Injective e ∧
      Set.InjOn (fun A : ZMat d n => A.submatrix e id) (realizations d n G) := by
  classical
  obtain ⟨A,hA⟩ := hG
  let V := Submodule.span ℚ (Set.range (rat A))
  let r := Module.finrank ℚ V
  obtain ⟨v,hv,hspan,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range (rat A))
  choose e he using hv
  have inj : Function.Injective e := by
    intro i j hij
    exact hind.injective ((he i).symm.trans ((congrArg (rat A) hij).trans (he j)))
  have hrn : r ≤ n := by
    simpa [r] using V.finrank_le
  have hrd : r ≤ d := by simpa using Fintype.card_le_of_injective e inj
  refine ⟨r,hrn,hrd,e,inj,?_⟩
  intro X hX Y hY hXY
  let b (k : Fin r) : Fin d → ℚ := Pi.single (e k) 1
  have hFb : (fun k => rankSource A (b k)) = v :=
    funext (fun k => (rankSource_unit A (e k)).trans (he k))
  have hXYb (k : Fin r) : rankSource X (b k) = rankSource Y (b k) := by
    simp only [b,rankSource_unit]
    exact funext (fun j => congrArg (fun Z : ZMat r n => ((Z k j : ℤ) : ℚ)) hXY)
  have hkX := (ker_eq_gram hA).trans (ker_eq_gram hX).symm
  have hkY := (ker_eq_gram hA).trans (ker_eq_gram hY).symm
  ext i j
  have hin : rankSource A (Pi.single i 1) ∈
      Submodule.span ℚ (Set.range fun k => rankSource A (b k)) :=
    by
    rw [hFb,hspan,rankSource_unit]
    exact Submodule.subset_span (Set.mem_range_self i)
  have h := recovery (rankSource A) (rankSource X) (rankSource Y) hkX.le hkY.le b hXYb _ hin
  rw [rankSource_unit,rankSource_unit] at h
  have hz : ((X i j : ℤ):ℚ) = ((Y i j : ℤ):ℚ) := congrFun h j
  exact_mod_cast hz

theorem ncard_le_principal_realizations {d n r : ℕ} (G : ZMat d d) (e : Fin r → Fin d)
    (H : Set.InjOn (fun A : ZMat d n => A.submatrix e id) (realizations d n G)) :
    realizationCount d n G ≤ realizationCount r n (G.submatrix e e) := by
  let f := fun A : ZMat d n => A.submatrix e id
  have hs : f '' realizations d n G ⊆ realizations r n (G.submatrix e e) := by
    rintro _ ⟨A,hA,rfl⟩
    exact (rowGram_submatrix_rows A e).trans (congrArg (fun U : ZMat d d => U.submatrix e e) hA)
  calc
    _ = (f '' realizations d n G).ncard := H.ncard_image.symm
    _ ≤ _ := Set.ncard_le_ncard hs (Counting.realizations_finite ..)

end HadamardCount.Listing
