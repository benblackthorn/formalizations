module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase078Q
import BHCatalogueCase078R
import BHCatalogueCase079Q
import BHCatalogueCase079R
import BHCatalogueCase080Q
import BHCatalogueCase080R
import BHCatalogueCase081Q
import BHCatalogueCase081R
import BHCatalogueCase082Q
import BHCatalogueCase082R
import BHCatalogueCase083Q
import BHCatalogueCase083R
import BHCatalogueCase084Q
import BHCatalogueCase084R
import BHCatalogueCase085Q
import BHCatalogueCase085R
import BHCatalogueCase086Q
import BHCatalogueCase086R
import BHCatalogueCase087Q
import BHCatalogueCase087R
import BHCatalogueCase088Q
import BHCatalogueCase088R
import BHCatalogueCase089Q
import BHCatalogueCase089R
import BHCatalogueCase090Q
import BHCatalogueCase090R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 79 through 91. -/
theorem rows079To091_valid : ∀ a ∈ rows079To091, Valid a := by
  unfold rows079To091
  refine List.forall_mem_cons.mpr ⟨combine case078Q case078R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case079Q case079R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case080Q case080R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case081Q case081R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case082Q case082R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case083Q case083R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case084Q case084R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case085Q case085R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case086Q case086R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case087Q case087R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case088Q case088R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case089Q case089R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case090Q case090R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
