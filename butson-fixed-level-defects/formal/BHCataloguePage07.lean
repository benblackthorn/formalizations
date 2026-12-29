module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase091Q
import BHCatalogueCase091R
import BHCatalogueCase092Q
import BHCatalogueCase092R
import BHCatalogueCase093Q
import BHCatalogueCase093R
import BHCatalogueCase094Q
import BHCatalogueCase094R
import BHCatalogueCase095Q
import BHCatalogueCase095R
import BHCatalogueCase096Q
import BHCatalogueCase096R
import BHCatalogueCase097Q
import BHCatalogueCase097R
import BHCatalogueCase098Q
import BHCatalogueCase098R
import BHCatalogueCase099Q
import BHCatalogueCase099R
import BHCatalogueCase100Q
import BHCatalogueCase100R
import BHCatalogueCase101Q
import BHCatalogueCase101R
import BHCatalogueCase102Q
import BHCatalogueCase102R
import BHCatalogueCase103Q
import BHCatalogueCase103R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 92 through 104. -/
theorem rows092To104_valid : ∀ a ∈ rows092To104, Valid a := by
  unfold rows092To104
  refine List.forall_mem_cons.mpr ⟨combine case091Q case091R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case092Q case092R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case093Q case093R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case094Q case094R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case095Q case095R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case096Q case096R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case097Q case097R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case098Q case098R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case099Q case099R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case100Q case100R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case101Q case101R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case102Q case102R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case103Q case103R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
