module

public import Order25PrintedWeightedTransportEquivs
import Order25PrintedWeightedFullSolution

/-! Show that (0,0,2,1) has a unique preimage under the constant-profile slot map at w = 2. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData

/-- The original destination reached from the ordered slot (0,0,0,1)
at clock two is among the actual reachable labels of the full statement. -/
theorem printedWeightedFullSecondClock :
    let w : Fˣ := ⟨2,3,by decide,by decide⟩
    let P : F → Equiv.Perm F := fun _ => Equiv.refl F
    ∃ z : WeightedPaperSlot, printedWeightedNext w P z = (0,0,2,1) := by
  dsimp only
  let w : Fˣ := ⟨2,3,by decide,by decide⟩
  let P : F → Equiv.Perm F := fun _ => Equiv.refl F
  change ∃ z : WeightedPaperSlot, printedWeightedNext w P z = (0,0,2,1)
  have h : Function.Bijective (printedWeightedNext w P) :=
    printedWeightedFull.2.2 w P
  exact h.2 (0,0,2,1)

/-- The same clock-two destination has exactly one native preimage. -/
theorem printedWeightedNativeSecondClock :
    let w : Fˣ := ⟨2,3,by decide,by decide⟩
    let P : F → Equiv.Perm F := fun _ => Equiv.refl F
    ∃ z : WeightedPaperSlot, printedWeightedNext w P z = (0,0,2,1) ∧
      ∀ y, printedWeightedNext w P y = (0,0,2,1) → y = z := by
  dsimp only
  let w : Fˣ := ⟨2,3,by decide,by decide⟩
  let P : F → Equiv.Perm F := fun _ => Equiv.refl F
  have bij := printed_weighted_full_native.2.2 w P
  obtain ⟨z,hz⟩ := bij.2 (0,0,2,1)
  refine ⟨z, (printedWeightedSlotEquiv_read w P z).symm.trans hz, ?_⟩
  intro y hy
  exact bij.1 (((printedWeightedSlotEquiv_read w P y).trans hy).trans hz.symm)

end LegendrePairs.Order25.FifthCensus.GapData
end
