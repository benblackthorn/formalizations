module

public import BHCatalogueListStatement

public section
noncomputable section
namespace BHCatalogue

/-- Physical verification for each entry, with the gap histogram, the counts
at exact levels two, four and eight, and the total number of strict gaps. -/
@[expose] def catalogueClaim : Prop :=
  catalogue.length = 143 ∧
    (∀ a ∈ catalogue, Valid a) ∧
    [0,1,2,3,4,5].map (fun g => catalogue.countP fun a => a.real - a.rational == g) =
      [101,19,4,6,10,3] ∧
    [2,4,8].map (fun d => catalogue.countP fun a => a.level == d) = [1,14,128] ∧
    (catalogue.countP fun a => decide (a.rational < a.real)) = 42

end BHCatalogue
end
