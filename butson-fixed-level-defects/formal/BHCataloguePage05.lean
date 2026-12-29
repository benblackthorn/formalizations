module

public import BHCatalogueListStatement
import BHCatalogueCombine
import BHCatalogueCase065Q
import BHCatalogueCase065R
import BHCatalogueCase066Q
import BHCatalogueCase066R
import BHCatalogueCase067Q
import BHCatalogueCase067R
import BHCatalogueCase068Q
import BHCatalogueCase068R
import BHCatalogueCase069Q
import BHCatalogueCase069R
import BHCatalogueCase070Q
import BHCatalogueCase070R
import BHCatalogueCase071Q
import BHCatalogueCase071R
import BHCatalogueCase072Q
import BHCatalogueCase072R
import BHCatalogueCase073Q
import BHCatalogueCase073R
import BHCatalogueCase074Q
import BHCatalogueCase074R
import BHCatalogueCase075Q
import BHCatalogueCase075R
import BHCatalogueCase076Q
import BHCatalogueCase076R
import BHCatalogueCase077Q
import BHCatalogueCase077R

public section

namespace BHCatalogue

/-- Both dimensions and the exact levels for records 66 through 78. -/
theorem rows066To078_valid : ∀ a ∈ rows066To078, Valid a := by
  unfold rows066To078
  refine List.forall_mem_cons.mpr ⟨combine case065Q case065R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case066Q case066R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case067Q case067R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case068Q case068R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case069Q case069R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case070Q case070R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case071Q case071R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case072Q case072R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case073Q case073R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case074Q case074R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case075Q case075R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case076Q case076R, ?_⟩
  refine List.forall_mem_cons.mpr ⟨combine case077Q case077R, ?_⟩
  intro a h
  exact (List.not_mem_nil h).elim

end BHCatalogue
