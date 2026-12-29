module

public import Order25PrintedWeightedFullStatement

/-! Show that replacing the fourth output coordinate by zero destroys bijectivity. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData

/-- Replacing the carried fourth slot by zero loses an actual label,
regardless of the other three output coordinates. -/
theorem printedWeightedDropFourth_false (w : Fˣ) (P : F → Equiv.Perm F) :
    ¬ Function.Bijective (fun (z : F × F × F × F) =>
      let s := z.1
      let d := z.2.1
      let k := z.2.2.1
      let x := z.2.2.2
      let j := k + (w : F)*x
      let r := (P k).symm (P k s - (w : F)*d)
      (r, ((w⁻¹ : Fˣ) : F)*(P j s - P j r), j, (0 : F))) := by
  intro h
  obtain ⟨z,hz⟩ := h.2 (0,0,2,1)
  have bad := congrArg (fun a : F × F × F × F => a.2.2.2) hz
  change (0 : F) = 1 at bad
  exact (by decide : (0 : F) ≠ 1) bad

end LegendrePairs.Order25.FifthCensus.GapData
end
