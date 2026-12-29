module

public import BHCatalogueCountStatement
import BHCataloguePage00
import BHCataloguePage01
import BHCataloguePage02
import BHCataloguePage03
import BHCataloguePage04
import BHCataloguePage05
import BHCataloguePage06
import BHCataloguePage07
import BHCataloguePage08
import BHCataloguePage09
import BHCataloguePage10

public section

namespace BHCatalogue

/-- The two physical dimensions and exact levels for the 143 supplied
representatives, with all three counts in the catalogue paragraph. -/
theorem catalogue_answer :
    catalogue.length = 143 ∧
      (∀ a ∈ catalogue, Valid a) ∧
      [0,1,2,3,4,5].map (fun g => catalogue.countP fun a => a.real - a.rational == g) =
        [101,19,4,6,10,3] ∧
      [2,4,8].map (fun d => catalogue.countP fun a => a.level == d) = [1,14,128] ∧
      (catalogue.countP fun a => decide (a.rational < a.real)) = 42 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · simp only [catalogue, List.forall_mem_append, and_assoc]
    exact ⟨rows001To013_valid, rows014To026_valid, rows027To039_valid, rows040To052_valid,
      rows053To065_valid, rows066To078_valid, rows079To091_valid, rows092To104_valid,
      rows105To117_valid, rows118To130_valid, rows131To143_valid⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end BHCatalogue
