module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase026Q
import BHCatalogueCase026R
import BHCatalogueCase027Q
import BHCatalogueCase027R
import BHCatalogueCase028Q
import BHCatalogueCase028R
import BHCatalogueCase029Q
import BHCatalogueCase029R
import BHCatalogueCase030Q
import BHCatalogueCase030R
import BHCatalogueCase031Q
import BHCatalogueCase031R
import BHCatalogueCase032Q
import BHCatalogueCase032R
import BHCatalogueCase033Q
import BHCatalogueCase033R
import BHCatalogueCase034Q
import BHCatalogueCase034R
import BHCatalogueCase035Q
import BHCatalogueCase035R
import BHCatalogueCase036Q
import BHCatalogueCase036R
import BHCatalogueCase037Q
import BHCatalogueCase037R
import BHCatalogueCase038Q
import BHCatalogueCase038R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 27 through 39. -/
theorem rows027To039_valid : ∀ a ∈ rows027To039, Valid a := by
  unfold rows027To039
  refine List.forall_mem_cons.mpr ⟨combine case026Q case026R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case027Q case027R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case028Q case028R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case029Q case029R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case030Q case030R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case031Q case031R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case032Q case032R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case033Q case033R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case034Q case034R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case035Q case035R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case036Q case036R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case037Q case037R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case038Q case038R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
