module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase130Q
import BHCatalogueCase130R
import BHCatalogueCase131Q
import BHCatalogueCase131R
import BHCatalogueCase132Q
import BHCatalogueCase132R
import BHCatalogueCase133Q
import BHCatalogueCase133R
import BHCatalogueCase134Q
import BHCatalogueCase134R
import BHCatalogueCase135Q
import BHCatalogueCase135R
import BHCatalogueCase136Q
import BHCatalogueCase136R
import BHCatalogueCase137Q
import BHCatalogueCase137R
import BHCatalogueCase138Q
import BHCatalogueCase138R
import BHCatalogueCase139Q
import BHCatalogueCase139R
import BHCatalogueCase140Q
import BHCatalogueCase140R
import BHCatalogueCase141Q
import BHCatalogueCase141R
import BHCatalogueCase142Q
import BHCatalogueCase142R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 131 through 143. -/
theorem rows131To143_valid : ∀ a ∈ rows131To143, Valid a := by
  unfold rows131To143
  refine List.forall_mem_cons.mpr ⟨combine case130Q case130R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case131Q case131R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case132Q case132R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case133Q case133R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case134Q case134R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case135Q case135R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case136Q case136R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case137Q case137R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case138Q case138R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case139Q case139R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case140Q case140R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case141Q case141R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case142Q case142R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
