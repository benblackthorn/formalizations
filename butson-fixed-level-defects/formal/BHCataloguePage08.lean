module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase104Q
import BHCatalogueCase104R
import BHCatalogueCase105Q
import BHCatalogueCase105R
import BHCatalogueCase106Q
import BHCatalogueCase106R
import BHCatalogueCase107Q
import BHCatalogueCase107R
import BHCatalogueCase108Q
import BHCatalogueCase108R
import BHCatalogueCase109Q
import BHCatalogueCase109R
import BHCatalogueCase110Q
import BHCatalogueCase110R
import BHCatalogueCase111Q
import BHCatalogueCase111R
import BHCatalogueCase112Q
import BHCatalogueCase112R
import BHCatalogueCase113Q
import BHCatalogueCase113R
import BHCatalogueCase114Q
import BHCatalogueCase114R
import BHCatalogueCase115Q
import BHCatalogueCase115R
import BHCatalogueCase116Q
import BHCatalogueCase116R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 105 through 117. -/
theorem rows105To117_valid : ∀ a ∈ rows105To117, Valid a := by
  unfold rows105To117
  refine List.forall_mem_cons.mpr ⟨combine case104Q case104R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case105Q case105R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case106Q case106R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case107Q case107R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case108Q case108R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case109Q case109R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case110Q case110R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case111Q case111R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case112Q case112R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case113Q case113R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case114Q case114R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case115Q case115R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case116Q case116R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
