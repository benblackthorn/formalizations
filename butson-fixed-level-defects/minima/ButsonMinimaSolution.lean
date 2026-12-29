module

public import BHGeometricResults
public import BHMinimalityStatement
public import BHCatalogueCountStatement
import BHMinimalitySolution
import BHCatalogueListSolution

public section

namespace ButsonMinima

/-- The smaller families, the excluded levels and the minimum exact level at order six. -/
theorem level_verified : BHGeometry.level := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := BHMinimality.answer
  exact ⟨a,b,c,d,e,f,g⟩

/-- Order six is minimal under the cited classifications in orders two through five. -/
theorem order_verified : BHGeometry.order := by
  obtain ⟨_,_,_,_,_,_,_,last⟩ := BHMinimality.answer
  exact last

/-- The 143 supplied exponent tables, their levels, dimensions and histogram. -/
theorem catalogue_answer : BHCatalogue.catalogueClaim :=
  BHCatalogue.catalogue_answer

end ButsonMinima
