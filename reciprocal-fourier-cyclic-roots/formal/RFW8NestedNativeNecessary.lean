module

public import RFW8NestedScalarTable
public import RFW8NestedFixedSuff

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open RF.Central11.W8Nested
  (actualFour actual_relative_zero RelativeZero forcedRoots forced_roots_actual validRoots
   enum_image_eq actualFive nestedRowCode nestedRowTag nested_row_tag_image set_five_code_read
   nested_row_code_read reflectedRowTag row_tag_reflect nested_table_from_relative)
open scoped Classical

/-- Full native necessity on the original nested chart carrier.
There is no modular primary coverage premise, nor an integer seed roster.
The genuine normalized determinant and actual finite scalar classification
are read through the same ascending labels. -/
theorem w8_nested_domain_integer_table {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {A : OneRepeatNormalizedChart} (domain : A∈nestedOneRepeatCharts)
    (seed : A.nestedIntegerZero) : A∈nestedIntegerZeroTable := by
  obtain ⟨hz,ha,hseed⟩ := seed
  let p (i : Fin 5) := (ascendingKeys A.Z hz i).val
  let c (j : Fin 4) := (ascendingKeys A.H ha j).val
  have pinj : Function.Injective p :=
    Subtype.val_injective.comp (ascendingKeys A.Z hz).injective
  have cinj : Function.Injective c :=
    Subtype.val_injective.comp (ascendingKeys A.H ha).injective
  have pImage : Finset.univ.image p=A.Z := enum_image_eq A.Z (ascendingKeys A.Z hz)
  have cImage : Finset.univ.image c=A.H := enum_image_eq A.H (ascendingKeys A.H ha)
  obtain ⟨row,hOutside,avoid⟩ := nested_chart_cases domain
  have hnot := Finset.mem_compl.mp hOutside
  have h1 : A.h≠1 := fun e => hnot (by simp [e])
  have hm : A.h≠-1 := fun e => hnot (by simp [e])
  have avoid1 (j : Fin 4) : c j≠1 := (avoid _ (ascendingKeys A.H ha j).property).1
  have zero : w8NestedAnalyticSum w A.h p c=0 :=
    (nested_integer_zero_iff_analytic_at hw A hz ha).mp ⟨hz,ha,hseed⟩
  let u := actualFour c
  have rel := actual_relative_zero hw p c A.h pinj cinj h1 avoid1 zero
  have lead : u.e3= -A.h*(1+u.e2+u.e4)-u.e1 := rel.1
  have roots : forcedRoots u.e1 u.e2 u.e4 A.h=A.H :=
    (forced_roots_actual c A.h lead).trans cImage
  have valid : validRoots u.e1 u.e2 u.e4 A.h := by
    refine ⟨by rw [roots,ha],h1,hm,?_⟩
    intro x hx
    rw [roots] at hx
    obtain ⟨x1,x10,xh⟩ := avoid x hx
    exact ⟨x1,by simpa only [show (-1:K)=10 by decide] using x10,xh⟩
  rw [nestedNormalizedRows_read,← nested_row_tag_image] at row
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp row
  have pcode : actualFive p=nestedRowCode i := by
    rw [set_five_code_read p A.Z pinj pImage,← hi,nested_row_code_read]
  have g : RelativeZero (nestedRowCode i) u.e1 u.e2 u.e4 A.h := by
    rw [← pcode]
    exact rel.2
  let p' (j : Fin 5) := -p j
  have p'inj : Function.Injective p' := by
    intro j k e
    apply pinj
    exact neg_injective e
  have p'Image : Finset.univ.image p'=A.Z.image (fun x => -x) := by
    rw [← pImage,Finset.image_image]; rfl
  have p'code : actualFive p'=nestedRowCode (reflectedRowTag i) := by
    rw [set_five_code_read p' _ p'inj p'Image,← hi,row_tag_reflect,nested_row_code_read]
  have z' : w8NestedAnalyticSum w A.h p' c=0 :=
    w8_nested_row_reflect_zero hw A.h p c zero
  have rel' := actual_relative_zero hw p' c A.h p'inj cinj h1 avoid1 z'
  have gr : RelativeZero (nestedRowCode (reflectedRowTag i)) u.e1 u.e2 u.e4 A.h := by
    rw [← p'code]
    exact rel'.2
  have got := nested_table_from_relative i u.e1 u.e2 u.e4 A.h g gr valid
  rw [hi,roots] at got
  exact got

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
