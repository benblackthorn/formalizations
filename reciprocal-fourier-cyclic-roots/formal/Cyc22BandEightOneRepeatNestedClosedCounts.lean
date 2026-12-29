module

public import Cyc22BandEightOneRepeatNestedExactCount
import RFW8NestedNativeNecessary
import RFW8NestedTableSuff

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open ZeroRepeat (inverseEvaluationRoot inverseEvaluationRoot_primitive)

/-- Complete exact analytic characterization of the original 84 normalized
nested charts, with actual determinant necessity and integer sufficiency. -/
theorem nested_analytic_classification (q : C22ProjectiveRoot) : NestedAnalyticClassification := by
  intro A
  constructor
  · exact w8_nested_table_domain_integer (inverseEvaluationRoot_primitive q)
  · rintro ⟨domain,seed⟩
    exact w8_nested_domain_integer_table (inverseEvaluationRoot_primitive q) domain seed

/-- The analytic classification gives 1,016,400 positive masks of width eight with nested
rows of overlap two. -/
theorem directedNestedOneRepeat_card_from_generated (q : C22ProjectiveRoot) :
    (directedNestedOneRepeat q).card = 1016400 :=
  directedNestedOneRepeat_card q (nested_analytic_classification q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
