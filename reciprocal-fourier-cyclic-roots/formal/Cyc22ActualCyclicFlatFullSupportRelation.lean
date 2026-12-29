module

public import Cyc22ActualTwoCutRelationZeroExtension
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! Every actual no-coloop label set over ℂ has a relation supported exactly on that set. One
deletion-rank equality at a time says the erased span is the same as the original span, so the
selected relation kernel has a vector nonzero at that coordinate. Avoid the finite collection of
proper coefficient-zero hyperplanes in this one kernel over ℂ. All forms are the original same-q
projective forms. No width, rank deficit size, matroid simple/circuit, Fourier support
classification, or count is used. A nonempty proper balanced cyclic flat is a direct consumer.
-/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- A finite family of linear tests, each individually somewhere
nonzero, is simultaneously nonzero at one point over an infinite
field. The induction avoids at most one scalar per previously active
test when moving along a line in the same space. -/
private theorem c22_exists_avoid_finite_linear_zero_tests
    {K V I : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (T : Finset I) (l : I → V →ₗ[K] K)
    (hTest : ∀ i ∈ T, ∃ v : V, l i v ≠ 0) :
    ∃ v : V, ∀ i ∈ T, l i v ≠ 0 := by
  classical
  revert hTest
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | @insert i T _hi ih =>
    intro hTest
    obtain ⟨v,hv⟩ := ih (fun j hj => hTest j (Finset.mem_insert_of_mem hj))
    by_cases hi : l i v = 0
    · obtain ⟨u,hu⟩ := hTest i (Finset.mem_insert_self i T)
      let bad : Finset K := insert 0 (T.image (fun j => -(l j v) / l j u))
      obtain ⟨t,ht⟩ := bad.exists_notMem
      have ht0 : t ≠ 0 := fun h => ht (Finset.mem_insert.mpr (Or.inl h))
      refine ⟨v + t • u,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with h | hjT
      · subst j
        simpa only [map_add,map_smul,smul_eq_mul,hi,zero_add] using mul_ne_zero ht0 hu
      · by_cases hU : l j u = 0
        · simpa only [map_add,map_smul,smul_eq_mul,hU,mul_zero,add_zero] using hv j hjT
        · intro hZero
          have hEq : l j v + t*l j u = 0 := by
            simpa only [map_add,map_smul,smul_eq_mul] using hZero
          have hMul : t*l j u = -(l j v) := eq_neg_of_add_eq_zero_right hEq
          have hT : t = -(l j v) / l j u := by
            rw [← hMul,mul_div_cancel_right₀ _ hU]
          exact ht (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j,hjT,hT.symm⟩))
    · refine ⟨v,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with h | hjT
      · subst j
        exact hi
      · exact hv j hjT

/-- Deleting i without changing rank makes its original form a linear
combination of the other selected forms. Subtract this combination
from the coefficient vector with a single 1 at i. -/
private theorem c22Actual_selectedKer_has_nonzero_coord
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hNo : C22CentralRankNoColoop q E) (i : ↥E) :
    ∃ c : (Fintype.linearCombination ℂ
      (fun j : ↥E => (c22PhysicalProjectiveDecone q).form j.val)).ker, c.val i ≠ 0 := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let v (j : ↥E) : C22ProjectiveForm := D.form j.val
  let w (j : ↥(E.erase i.val)) : C22ProjectiveForm := D.form j.val
  let L := Fintype.linearCombination ℂ v
  let M := Fintype.linearCombination ℂ w
  change ∃ c : L.ker, c.val i ≠ 0
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  let : FiniteDimensional ℂ L.range := LinearMap.finiteDimensional_range L
  have hLRange : L.range = Submodule.span ℂ (Set.range v) := Fintype.range_linearCombination ℂ v
  have hMRange : M.range = Submodule.span ℂ (Set.range w) := Fintype.range_linearCombination ℂ w
  have hMono : M.range ≤ L.range := by
    rw [hMRange,hLRange]
    apply Submodule.span_mono
    rintro x ⟨j,rfl⟩
    exact ⟨⟨j.val,(Finset.mem_erase.mp j.property).2⟩,rfl⟩
  have hRank : Module.finrank ℂ M.range = Module.finrank ℂ L.range := by
    rw [hMRange,hLRange]
    exact hNo i.val i.property
  have hEqual : M.range = L.range := Submodule.eq_of_le_of_finrank_eq hMono hRank
  have hForm : D.form i.val ∈ M.range := by
    rw [hEqual,hLRange]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp hForm
  let aE (j : ↥E) := zeroExtend22 (E.erase i.val) a j.val
  have hExt : zeroExtend22 E aE = zeroExtend22 (E.erase i.val) a := by
    funext j
    by_cases hj : j ∈ E
    · exact c22Actual_zeroExtend22_apply_selected E aE ⟨j,hj⟩
    · have hErase : j ∉ E.erase i.val := fun h => hj (Finset.mem_erase.mp h).2
      simp only [zeroExtend22,dite_eq_right hj,dite_eq_right hErase]
  have hLa : L aE = D.form i.val := calc
    L aE = ∑ j : ↥E, aE j • D.form j.val := rfl
    _ = ∑ j : FourierTag22, zeroExtend22 E aE j • D.form j :=
      (c22Actual_zeroExtend22_form_sum q E aE).symm
    _ = ∑ j : FourierTag22, zeroExtend22 (E.erase i.val) a j • D.form j := by rw [hExt]
    _ = M a := c22Actual_zeroExtend22_form_sum q (E.erase i.val) a
    _ = D.form i.val := ha
  have hLi : L (Pi.single i (1 : ℂ)) = D.form i.val :=
    (Fintype.linearCombination_apply_single ℂ v i 1).trans (one_smul ℂ _)
  have hKer : Pi.single i (1 : ℂ) - aE ∈ L.ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,hLi,hLa,sub_self]
  refine ⟨⟨Pi.single i (1 : ℂ) - aE,hKer⟩,?_⟩
  change (Pi.single i (1 : ℂ) : ↥E → ℂ) i - zeroExtend22 (E.erase i.val) a i.val ≠ 0
  have hiErase : i.val ∉ E.erase i.val := fun h => (Finset.mem_erase.mp h).1 rfl
  simp only [Pi.single_eq_same,zeroExtend22,dite_eq_right hiErase,sub_zero]
  exact one_ne_zero

/-- A relation in the original forms with precisely the original
labels as its support. Only the actual delete-rank equalities matter. -/
theorem c22Actual_exists_fullSupportRelation_of_noColoop
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hNo : C22CentralRankNoColoop q E) :
    ∃ d : FourierTag22 → ℂ,
      (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      ∀ i : FourierTag22, d i ≠ 0 ↔ i ∈ E := by
  let L := Fintype.linearCombination ℂ (fun j : ↥E => (c22PhysicalProjectiveDecone q).form j.val)
  let ev (i : ↥E) : L.ker →ₗ[ℂ] ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : ↥E => ℂ) i).comp L.ker.subtype
  have hEach (i : ↥E) : ∃ c : L.ker, ev i c ≠ 0 :=
    c22Actual_selectedKer_has_nonzero_coord q E hNo i
  obtain ⟨c,hc⟩ := c22_exists_avoid_finite_linear_zero_tests Finset.univ ev (fun i _ => hEach i)
  refine ⟨zeroExtend22 E c.val,(c22Actual_zeroExtend22_form_sum q E c.val).trans
    (LinearMap.mem_ker.mp c.property),?_⟩
  intro i
  refine ⟨c22Actual_zeroExtend22_support_subset E c.val i,?_⟩
  intro hi hz
  have hc' : c.val ⟨i,hi⟩ ≠ 0 := hc ⟨i,hi⟩ (Finset.mem_univ _)
  exact hc' ((c22Actual_zeroExtend22_apply_selected E c.val ⟨i,hi⟩).symm.trans hz)

/-- Nonemptiness upgrades the exact-support relation to a nonzero one. -/
theorem c22Actual_exists_fullSupportRelation_of_properBalancedCyclicFlat
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E) :
    ∃ d : FourierTag22 → ℂ, d ≠ 0 ∧
      (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      ∀ i : FourierTag22, d i ≠ 0 ↔ i ∈ E := by
  obtain ⟨d,hRel,hSupport⟩ := c22Actual_exists_fullSupportRelation_of_noColoop q E hCyc.noColoop
  obtain ⟨i,hi⟩ := hCyc.nonempty
  exact ⟨d,fun h => (hSupport i).2 hi (congrFun h i),hRel,hSupport⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
