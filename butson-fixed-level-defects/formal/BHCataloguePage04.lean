module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase052Q
import BHCatalogueCase052R
import BHCatalogueCase053Q
import BHCatalogueCase053R
import BHCatalogueCase054Q
import BHCatalogueCase054R
import BHCatalogueCase055Q
import BHCatalogueCase055R
import BHCatalogueCase056Q
import BHCatalogueCase056R
import BHCatalogueCase057Q
import BHCatalogueCase057R
import BHCatalogueCase058Q
import BHCatalogueCase058R
import BHCatalogueCase059Q
import BHCatalogueCase059R
import BHCatalogueCase060Q
import BHCatalogueCase060R
import BHCatalogueCase061Q
import BHCatalogueCase061R
import BHCatalogueCase062Q
import BHCatalogueCase062R
import BHCatalogueCase063Q
import BHCatalogueCase063R
import BHCatalogueCase064Q
import BHCatalogueCase064R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 53 through 65. -/
theorem rows053To065_valid : ∀ a ∈ rows053To065, Valid a := by
  unfold rows053To065
  refine List.forall_mem_cons.mpr ⟨combine case052Q case052R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case053Q case053R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case054Q case054R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case055Q case055R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case056Q case056R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case057Q case057R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case058Q case058R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case059Q case059R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case060Q case060R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case061Q case061R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case062Q case062R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case063Q case063R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case064Q case064R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
