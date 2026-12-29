module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase013Q
import BHCatalogueCase013R
import BHCatalogueCase014Q
import BHCatalogueCase014R
import BHCatalogueCase015Q
import BHCatalogueCase015R
import BHCatalogueCase016Q
import BHCatalogueCase016R
import BHCatalogueCase017Q
import BHCatalogueCase017R
import BHCatalogueCase018Q
import BHCatalogueCase018R
import BHCatalogueCase019Q
import BHCatalogueCase019R
import BHCatalogueCase020Q
import BHCatalogueCase020R
import BHCatalogueCase021Q
import BHCatalogueCase021R
import BHCatalogueCase022Q
import BHCatalogueCase022R
import BHCatalogueCase023Q
import BHCatalogueCase023R
import BHCatalogueCase024Q
import BHCatalogueCase024R
import BHCatalogueCase025Q
import BHCatalogueCase025R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 14 through 26. -/
theorem rows014To026_valid : ∀ a ∈ rows014To026, Valid a := by
  unfold rows014To026
  refine List.forall_mem_cons.mpr ⟨combine case013Q case013R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case014Q case014R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case015Q case015R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case016Q case016R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case017Q case017R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case018Q case018R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case019Q case019R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case020Q case020R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case021Q case021R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case022Q case022R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case023Q case023R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case024Q case024R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case025Q case025R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
