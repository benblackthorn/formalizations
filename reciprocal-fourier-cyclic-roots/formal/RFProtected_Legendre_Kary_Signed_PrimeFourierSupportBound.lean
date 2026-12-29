module

public import RFProtected_Legendre_Kary_Signed_PrimeFourierMinor
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin

public section

/-! Prime cyclic support uncertainty over a characteristic-zero field. -/

namespace Legendre.Kary.Signed.Laurent.FourierNewton

variable {p : ℕ} {K : Type*} [Field K]

/-- The unnormalized forward transform with phase root z. -/
@[expose] def fourierEval [NeZero p] (z : K) (f : ZMod p → K) (a : ZMod p) : K :=
  ∑ x, f x * z ^ (a.val * x.val)

open Classical in
/-- Indices where the given function is nonzero. -/
@[expose] noncomputable def supportSites [NeZero p] (f : ZMod p → K) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => f x ≠ 0)

theorem prime_fourier_support_bound [Fact p.Prime] [CharZero K] {z : K}
    (hz : IsPrimitiveRoot z p) (f : ZMod p → K) (nonzero : ∃ x, f x ≠ 0) :
    p + 1 ≤ (supportSites f).card + (supportSites (fourierEval z f)).card := by
  classical
  let S := supportSites f
  let Z := (supportSites (fourierEval z f))ᶜ
  have zcount : (supportSites (fourierEval z f)).card + Z.card = p := by
    simp only [Z, Finset.card_compl, ZMod.card]
    have bound : (supportSites (fourierEval z f)).card ≤ p := by
      simpa only [ZMod.card] using Finset.card_le_univ (s := supportSites (fourierEval z f))
    omega
  by_contra! fail
  change S.card + (supportSites (fourierEval z f)).card < p + 1 at fail
  have scarce : S.card ≤ Z.card := by omega
  obtain ⟨B, hB, cardB⟩ := Finset.exists_subset_card_eq scarce
  let s : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let t : Fin S.card ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using cardB)).symm
  let a (i : Fin S.card) := (t i).val
  let b (j : Fin S.card) := (s j).val
  let A := Matrix.of (fun i j : Fin S.card => z ^ ((a i).val * (b j).val))
  let k (j : Fin S.card) := f (b j)
  have injA : Function.Injective a := fun i j h => t.injective (Subtype.ext h)
  have injB : Function.Injective b := fun i j h => s.injective (Subtype.ext h)
  have nz : A.det ≠ 0 := prime_fourier_minor hz a b injA injB
  have AF : A.mulVec k = 0 := by
    funext i
    have pzero : fourierEval z f (a i) = 0 := by
      have h : a i ∈ Z := hB (t i).property
      by_contra! H
      exact (Finset.mem_compl.mp h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H⟩)
    change (∑ j : Fin S.card, z ^ ((a i).val * (b j).val) * f (b j)) = 0
    let term (x : ZMod p) := f x * z ^ ((a i).val * x.val)
    calc
      _ = ∑ x : ↥S, term x.val := by
        apply Fintype.sum_equiv s
        intro j
        exact mul_comm _ _
      _ = ∑ x ∈ S, term x := Finset.sum_coe_sort _ _
      _ = ∑ x : ZMod p, term x := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ H
        have Zx : f x = 0 := by simpa [S, supportSites] using H
        simp [term, Zx]
      _ = 0 := pzero
  have vzero : k = 0 := Matrix.eq_zero_of_mulVec_eq_zero nz AF
  obtain ⟨x, nx⟩ := nonzero
  have xs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, nx⟩
  obtain ⟨j, jj⟩ := s.surjective ⟨x, xs⟩
  have kZero := congrFun vzero j
  apply nx
  simpa [k, b, jj] using kZero

end Legendre.Kary.Signed.Laurent.FourierNewton
