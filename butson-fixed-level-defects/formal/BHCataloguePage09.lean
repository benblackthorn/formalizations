module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase117Q
import BHCatalogueCase117R
import BHCatalogueCase118Q
import BHCatalogueCase118R
import BHCatalogueCase119Q
import BHCatalogueCase119R
import BHCatalogueCase120Q
import BHCatalogueCase120R
import BHCatalogueCase121Q
import BHCatalogueCase121R
import BHCatalogueCase122Q
import BHCatalogueCase122R
import BHCatalogueCase123Q
import BHCatalogueCase123R
import BHCatalogueCase124Q
import BHCatalogueCase124R
import BHCatalogueCase125Q
import BHCatalogueCase125R
import BHCatalogueCase126Q
import BHCatalogueCase126R
import BHCatalogueCase127Q
import BHCatalogueCase127R
import BHCatalogueCase128Q
import BHCatalogueCase128R
import BHCatalogueCase129Q
import BHCatalogueCase129R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 118 through 130. -/
theorem rows118To130_valid : ∀ a ∈ rows118To130, Valid a := by
  unfold rows118To130
  refine List.forall_mem_cons.mpr ⟨combine case117Q case117R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case118Q case118R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case119Q case119R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case120Q case120R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case121Q case121R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case122Q case122R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case123Q case123R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case124Q case124R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case125Q case125R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case126Q case126R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case127Q case127R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case128Q case128R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case129Q case129R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
