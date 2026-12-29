module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase039Q
import BHCatalogueCase039R
import BHCatalogueCase040Q
import BHCatalogueCase040R
import BHCatalogueCase041Q
import BHCatalogueCase041R
import BHCatalogueCase042Q
import BHCatalogueCase042R
import BHCatalogueCase043Q
import BHCatalogueCase043R
import BHCatalogueCase044Q
import BHCatalogueCase044R
import BHCatalogueCase045Q
import BHCatalogueCase045R
import BHCatalogueCase046Q
import BHCatalogueCase046R
import BHCatalogueCase047Q
import BHCatalogueCase047R
import BHCatalogueCase048Q
import BHCatalogueCase048R
import BHCatalogueCase049Q
import BHCatalogueCase049R
import BHCatalogueCase050Q
import BHCatalogueCase050R
import BHCatalogueCase051Q
import BHCatalogueCase051R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 40 through 52. -/
theorem rows040To052_valid : ∀ a ∈ rows040To052, Valid a := by
  unfold rows040To052
  refine List.forall_mem_cons.mpr ⟨combine case039Q case039R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case040Q case040R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case041Q case041R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case042Q case042R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case043Q case043R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case044Q case044R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case045Q case045R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case046Q case046R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case047Q case047R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case048Q case048R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case049Q case049R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case050Q case050R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case051Q case051R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
