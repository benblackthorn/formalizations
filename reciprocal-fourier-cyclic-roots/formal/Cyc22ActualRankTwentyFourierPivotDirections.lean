module

import Cyc22ActualTwoCutRelationZeroExtension
public import Cyc22ActualPositiveTransformRelationSupport
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Finset.Sum

public section

/-! Two same-shore literal pivots for an actual complex relation space of dimension two. After
taking the kernel of one evaluation, the second evaluation is chosen from a nonzero vector in
that kernel. One subtraction makes the first vector zero at the second pivot. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem c22_exists_nonzero_coordinate {F ι : Type*} [Field F]
    (u : ι → F) (hu : u ≠ 0) : ∃ k, u k ≠ 0 := by
  classical
  by_contra h
  apply hu
  funext k
  change u k = 0
  by_contra hk
  exact h ⟨k, hk⟩

/-- The allowed evaluations need only detect every nonzero vector of P.
No particular indexing of those evaluations is chosen in advance. -/
theorem c22_exists_two_coordinate_pivot_directions {F ι : Type*} [Field F]
    (P : Submodule F (ι → F)) [FiniteDimensional F ↥P] (S : Set ι)
    (hDim : Module.finrank F ↥P = 2)
    (hDetect : ∀ u : ι → F, u ∈ P → u ≠ 0 → ∃ i ∈ S, u i ≠ 0) :
    ∃ i j : ι, i ∈ S ∧ j ∈ S ∧ i ≠ j ∧
      ∃ u v : ι → F, u ∈ P ∧ v ∈ P ∧
        u i ≠ 0 ∧ u j = 0 ∧ v i = 0 ∧ v j ≠ 0 := by
  classical
  have hP : P ≠ ⊥ := by
    intro h
    have hZero : Module.finrank F ↥P = 0 := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨x, hxP, hx⟩ := P.ne_bot_iff.mp hP
  obtain ⟨i, hi, hxI⟩ := hDetect x hxP hx
  let cut : ↥P →ₗ[F] F := (LinearMap.proj i : (ι → F) →ₗ[F] F).comp P.subtype
  have hSmall : Module.finrank F F < Module.finrank F ↥P := by
    simpa only [CommSemiring.finrank_self, hDim] using (show (1 : ℕ) < 2 by decide)
  obtain ⟨v, hvCut, hv⟩ := cut.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := cut) hSmall)
  have hvI : v.val i = 0 := LinearMap.mem_ker.mp hvCut
  have hvVal : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨j, hj, hvJ⟩ := hDetect v.val v.property hvVal
  have hij : i ≠ j := fun h => hvJ (h ▸ hvI)
  let u := x - (x j / v.val j) • v.val
  refine ⟨i, j, hi, hj, hij, u, v.val, P.sub_mem hxP (P.smul_mem _ v.property),
    ?_, ?_, ?_, hvI, hvJ⟩
  · exact v.property
  · change x i - (x j / v.val j) * v.val i ≠ 0
    simpa only [hvI, mul_zero, sub_zero] using hxI
  · change x j - (x j / v.val j) * v.val j = 0
    rw [div_mul_cancel₀ _ hvJ, sub_self]

/-- On the original selected 11+11 labels, rank 20 supplies two
complex directions with complementary pivots at literal Fourier tags.
Both relations are extended by zero outside E. -/
theorem c22Actual_exists_rankTwentyFourierPivotDirections (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (hLeft : E.toLeft.card = 11)
    (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    ∃ i j : Fin 22, i ≠ j ∧ Sum.inr i ∈ E ∧ Sum.inr j ∈ E ∧
      ∃ u v : FourierTag22 → ℂ,
        (∀ k : FourierTag22, k ∉ E → u k = 0 ∧ v k = 0) ∧
        (∑ k : FourierTag22, u k • (c22PhysicalProjectiveDecone q).form k) = 0 ∧
        (∑ k : FourierTag22, v k • (c22PhysicalProjectiveDecone q).form k) = 0 ∧
        u (Sum.inr i) ≠ 0 ∧ u (Sum.inr j) = 0 ∧
        v (Sum.inr i) = 0 ∧ v (Sum.inr j) ≠ 0 := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let f : ↥E → C22ProjectiveForm := fun k => D.form k.val
  let L := Fintype.linearCombination ℂ f
  let P := L.ker
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  have hRange : Module.finrank ℂ L.range = D.centralRank E :=
    congrArg (fun Q : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ Q)
      (Fintype.range_linearCombination ℂ f)
  have hDomain : Module.finrank ℂ (↥E → ℂ) = E.card :=
    (Module.finrank_pi ℂ).trans (Fintype.card_coe E)
  have hNull : D.centralRank E + Module.finrank ℂ ↥P = E.card := by
    simpa only [P, hRange, hDomain] using LinearMap.finrank_range_add_finrank_ker L
  have hE : E.toLeft.card + E.toRight.card = E.card := Finset.card_toLeft_add_card_toRight
  have hR : D.centralRank E = 20 := hRank20
  have hDim : Module.finrank ℂ ↥P = 2 := by omega
  have hRel (u : ↥E → ℂ) (hu : u ∈ P) :
      (∑ k : FourierTag22, zeroExtend22 E u k • D.form k) = 0 :=
    (c22Actual_zeroExtend22_form_sum q E u).trans (LinearMap.mem_ker.mp hu)
  let S : Set ↥E := {k | ∃ i : Fin 22, k.val = Sum.inr i}
  have hDetect (u : ↥E → ℂ) (hu : u ∈ P) (hNonzero : u ≠ 0) :
      ∃ k ∈ S, u k ≠ 0 := by
    let d := zeroExtend22 E u
    have hFourier : c22ActualRelationFourierWord d ≠ 0 :=
      c22Actual_relationFourierWord_ne_zero q d
        (c22Actual_zeroExtend22_ne_zero E u hNonzero) (hRel u hu)
    obtain ⟨i, hi⟩ := c22_exists_nonzero_coordinate (c22ActualRelationFourierWord d) hFourier
    have hiE : Sum.inr i ∈ E := c22Actual_zeroExtend22_support_subset E u (Sum.inr i) hi
    let k : ↥E := ⟨Sum.inr i, hiE⟩
    refine ⟨k, ⟨i, rfl⟩, ?_⟩
    intro hk
    exact hi ((c22Actual_zeroExtend22_apply_selected E u k).trans hk)
  obtain ⟨i, j, hi, hj, hij, u, v, hu, hv, huI, huJ, hvI, hvJ⟩ :=
    c22_exists_two_coordinate_pivot_directions P S hDim hDetect
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hab : a ≠ b := by
    intro heq
    exact hij (Subtype.ext (ha.trans
        ((congrArg (Sum.inr : Fin 22 → FourierTag22) heq).trans hb.symm)))
  refine ⟨a, b, hab, ha ▸ i.property, hb ▸ j.property, zeroExtend22 E u, zeroExtend22 E v,
    ?_, hRel u hu, hRel v hv, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨by simp only [zeroExtend22, dite_eq_right hk],
      by simp only [zeroExtend22, dite_eq_right hk]⟩
  · rw [← ha, c22Actual_zeroExtend22_apply_selected]
    exact huI
  · rw [← hb, c22Actual_zeroExtend22_apply_selected]
    exact huJ
  · rw [← ha, c22Actual_zeroExtend22_apply_selected]
    exact hvI
  · rw [← hb, c22Actual_zeroExtend22_apply_selected]
    exact hvJ

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
