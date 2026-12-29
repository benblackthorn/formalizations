module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase000Q
import BHCatalogueCase000R
import BHCatalogueCase001Q
import BHCatalogueCase001R
import BHCatalogueCase002Q
import BHCatalogueCase002R
import BHCatalogueCase003Q
import BHCatalogueCase003R
import BHCatalogueCase004Q
import BHCatalogueCase004R
import BHCatalogueCase005Q
import BHCatalogueCase005R
import BHCatalogueCase006Q
import BHCatalogueCase006R
import BHCatalogueCase007Q
import BHCatalogueCase007R
import BHCatalogueCase008Q
import BHCatalogueCase008R
import BHCatalogueCase009Q
import BHCatalogueCase009R
import BHCatalogueCase010Q
import BHCatalogueCase010R
import BHCatalogueCase011Q
import BHCatalogueCase011R
import BHCatalogueCase012Q
import BHCatalogueCase012R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 1 through 13. -/
theorem rows001To013_valid : ∀ a ∈ rows001To013, Valid a := by
  unfold rows001To013
  refine List.forall_mem_cons.mpr ⟨combine case000Q case000R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case001Q case001R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case002Q case002R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case003Q case003R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case004Q case004R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case005Q case005R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case006Q case006R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case007Q case007R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case008Q case008R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case009Q case009R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case010Q case010R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case011Q case011R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case012Q case012R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
