module

public import RFW8NestedUniversalSuff
public import Cyc22BandEightOneRepeatNestedIntegerTable
import Cyc22BandEightOneRepeatMountParameters
import Mathlib.Data.Fin.VecNotation

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators

private def pairR (i : Fin 6) : K := ![2,2,2,3,3,4] i
private def pairS (i : Fin 6) : K := ![3,4,5,4,5,5] i

private def w8SuffChart (z : Fin 5 → K) (h : K) (a : Fin 4 → K) :
    OneRepeatNormalizedChart :=
  ⟨Finset.univ.image z,h,Finset.univ.image a⟩

private def w8CentralNames : Finset OneRepeatNormalizedChart :=
  (Finset.univ : Finset (Fin 6 × Fin 6)).image fun p =>
    w8SuffChart (w8SymmetricRows (pairR p.1) (pairS p.1)) 0
      (w8SymmetricCols (pairR p.2) (pairS p.2))

private def w8ProgressionParameters : Finset (K × K) :=
  (({2,3,4,5,6,7,8,9} : Finset K).product ({2,3,4,5} : Finset K)).filter
    fun p => p.1≠p.2 ∧ p.1≠ -p.2

private def w8ProgressionNames : Finset OneRepeatNormalizedChart :=
  w8ProgressionParameters.image fun p =>
    w8SuffChart w8ProgressionRows (-p.1) (w8ProgressionCols p.1 p.2)

private def w8FixedReflectedNames : Finset OneRepeatNormalizedChart :=
  (Finset.univ : Finset (Fin 11 × Bool × Bool)).image fun p =>
    w8SuffChart (fun i => applyKeySign p.2.1 (w8NestedFixedRows p.1 i))
      (applyKeySign p.2.2 (w8NestedFixedCenter p.1))
      (fun i => applyKeySign p.2.2 (w8NestedFixedCols p.1 i))

theorem chart_eq_iff (A B : OneRepeatNormalizedChart) :
    A = B ↔ A.Z = B.Z ∧ A.h = B.h ∧ A.H = B.H := by
  cases A
  cases B
  simp

theorem chart_lookup (A : OneRepeatNormalizedChart) :
    A ∈ nestedIntegerZeroTable ↔ ∃ B : ↥nestedIntegerZeroTable, A = B.val := by
  constructor
  · intro h
    exact ⟨⟨A,h⟩,rfl⟩
  · rintro ⟨B,rfl⟩
    exact B.property

private theorem literal_subset (S T : Finset OneRepeatNormalizedChart)
    (read : ∀ A : ↥S, A.val ∈ T) : S ⊆ T := by
  intro A h
  exact read ⟨A,h⟩

/-- Pure literal name equality: central and progression families, plus
independent row and column reflections of the eleven fixed identities.
There is no determinant test in this equality. -/
private theorem w8_nested_table_families :
    nestedIntegerZeroTable=w8CentralNames∪w8ProgressionNames∪w8FixedReflectedNames := by
  apply Finset.Subset.antisymm
  · apply literal_subset
    simp only [w8CentralNames,w8ProgressionNames,w8FixedReflectedNames,
      Finset.mem_union,Finset.mem_image,chart_eq_iff]
    decide +kernel
  · simp only [w8CentralNames,w8ProgressionNames,w8FixedReflectedNames,
      Finset.union_subset_iff,Finset.image_subset_iff,chart_lookup,chart_eq_iff]
    decide +kernel

/-- Only the original 84 literal geometry records are compared.
Membership is then proved in the actual structural domain using
powerset membership, rather than by searching that domain. -/
private theorem w8_table_geometry {A : OneRepeatNormalizedChart}
    (known : A∈nestedIntegerZeroTable) :
    A.Z.card=5 ∧ A.H.card=4 ∧ A.Z∈nestedNormalizedRowsLiteral ∧
      A.h∉({-1,1} : Finset K) ∧
      ∀ x∈A.H,x≠ -1 ∧ x≠1 ∧ x≠A.h := by
  have eq : nestedIntegerZeroTable.filter (fun B =>
      B.Z.card=5 ∧ B.H.card=4 ∧ B.Z∈nestedNormalizedRowsLiteral ∧
      B.h∉({-1,1} : Finset K) ∧
      ∀ x∈B.H,x≠ -1 ∧ x≠1 ∧ x≠B.h)=nestedIntegerZeroTable := by decide +kernel
  have yes : A∈nestedIntegerZeroTable.filter (fun B =>
      B.Z.card=5 ∧ B.H.card=4 ∧ B.Z∈nestedNormalizedRowsLiteral ∧
      B.h∉({-1,1} : Finset K) ∧
      ∀ x∈B.H,x≠ -1 ∧ x≠1 ∧ x≠B.h) := eq.symm ▸ known
  exact (Finset.mem_filter.mp yes).2

private theorem w8_table_domain {A : OneRepeatNormalizedChart}
    (known : A∈nestedIntegerZeroTable) : A∈nestedOneRepeatCharts := by
  classical
  obtain ⟨_,ha,rows,h,avoid⟩ := w8_table_geometry known
  exact nested_chart_mem_of_labels (by rwa [nestedNormalizedRows_read])
    (Finset.mem_compl.mpr h) ha avoid

private theorem w8_equal_order {n : ℕ} (a b : Fin n → K)
    (inj : Function.Injective a) (eq : Finset.univ.image a=Finset.univ.image b) :
    ∃ σ : Equiv.Perm (Fin n),∀ i,a i=b (σ i) := by
  classical
  have reach (i : Fin n) : ∃ j : Fin n,b j=a i := by
    have mem : a i∈Finset.univ.image b := by
      rw [← eq]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp mem
    exact ⟨j,e⟩
  let f : Fin n → Fin n := fun i => Classical.choose (reach i)
  have read (i : Fin n) : b (f i)=a i := Classical.choose_spec (reach i)
  have fi : Function.Injective f := by
    intro i j he
    apply inj
    rw [← read i,← read j,he]
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,
    fun i => (read i).symm⟩

/-- Exact constructed arrays are converted to the old ascending orders
before using the actual circular integer zero receiver. -/
private theorem w8_analytic_seed_of_actual_images {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {A : OneRepeatNormalizedChart} (hz : A.Z.card=5) (ha : A.H.card=4)
    (z : Fin 5 → K) (a : Fin 4 → K)
    (e : w8SuffChart z A.h a=A)
    (zero : w8NestedAnalyticSum w A.h z a=0) : A.nestedIntegerZero := by
  let z' := fun i : Fin 5 => (ascendingKeys A.Z hz i).val
  let a' := fun i : Fin 4 => (ascendingKeys A.H ha i).val
  have asc {n : ℕ} (S : Finset K) (h : S.card=n) :
      Finset.univ.image (fun i : Fin n => (ascendingKeys S h i).val)=S := by
    classical
    ext x
    constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      exact (ascendingKeys S h i).property
    · intro m
      obtain ⟨i,hi⟩ := (ascendingKeys S h).surjective ⟨x,m⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  have zI : Function.Injective z' :=
    Subtype.val_injective.comp (ascendingKeys A.Z hz).injective
  have aI : Function.Injective a' :=
    Subtype.val_injective.comp (ascendingKeys A.H ha).injective
  have zr := congrArg OneRepeatNormalizedChart.Z e
  have ar := congrArg OneRepeatNormalizedChart.H e
  change Finset.univ.image z=A.Z at zr
  change Finset.univ.image a=A.H at ar
  obtain ⟨σ,hr⟩ := w8_equal_order z' z zI
    ((asc A.Z hz).trans zr.symm)
  obtain ⟨τ,hc⟩ := w8_equal_order a' a aI
    ((asc A.H ha).trans ar.symm)
  apply (nested_integer_zero_iff_analytic_at hw A hz ha).mpr
  change w8NestedAnalyticSum w A.h z' a'=0
  rw [funext hr,funext hc]
  exact w8_nested_relabel_zero w A.h z a σ τ zero

private theorem w8_reflected_fixed_zero {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (i : Fin 11) (r c : Bool) :
    w8NestedAnalyticSum w (applyKeySign c (w8NestedFixedCenter i))
      (fun j => applyKeySign r (w8NestedFixedRows i j))
      (fun j => applyKeySign c (w8NestedFixedCols i j))=0 := by
  have zero := w8_nested_fixed_analytic_zero hw i
  cases r <;> cases c <;> simp [applyKeySign]
  · exact zero
  · exact w8_nested_col_reflect_zero hw _ _ _ zero
  · exact w8_nested_row_reflect_zero hw _ _ _ zero
  · exact w8_nested_col_reflect_zero hw _ _ _ (w8_nested_row_reflect_zero hw _ _ _ zero)

/-- Complete sufficiency half on the actual old 84-name nested chart
table. The symmetric/progression arms are universal, and the residual
arms are the eleven fixed integer identities and their exact reflections. -/
theorem w8_nested_table_domain_integer {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {A : OneRepeatNormalizedChart} (accepted : A∈nestedIntegerZeroTable) :
    A∈nestedOneRepeatCharts ∧ A.nestedIntegerZero := by
  refine ⟨w8_table_domain accepted,?_⟩
  obtain ⟨hz,ha,_,_,_⟩ := w8_table_geometry accepted
  rw [w8_nested_table_families] at accepted
  rcases Finset.mem_union.mp accepted with centOrProg | fixed
  · rcases Finset.mem_union.mp centOrProg with central | progression
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp central
      apply w8_analytic_seed_of_actual_images hw hz ha _ _ rfl
      exact w8_nested_symmetric_zero w (pairR i) (pairS i) (pairR j) (pairS j)
    · obtain ⟨⟨t,a⟩,_,rfl⟩ := Finset.mem_image.mp progression
      apply w8_analytic_seed_of_actual_images hw hz ha _ _ rfl
      exact w8_nested_progression_zero hw t a
  · obtain ⟨⟨i,r,c⟩,_,rfl⟩ := Finset.mem_image.mp fixed
    apply w8_analytic_seed_of_actual_images hw hz ha _ _ rfl
    exact w8_reflected_fixed_zero hw i r c

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
