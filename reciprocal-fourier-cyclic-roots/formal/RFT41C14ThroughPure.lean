module

public import RFT41C14ThreeCount

public section

/- Uses only the pure incidence formula; every mixed profile in widths four through seven
remains an actual rank expression. -/
noncomputable section
namespace RF.T41.Fourteen.Rows

/-- Total contribution of single-parity masks at the selected widths. -/
@[expose] def pureMass (s t : ℕ) : ℤ :=
  (2 * ((7 : ℕ).choose s : ℤ)) * aggregate s (fun k => Htotal k t) +
  aggregate s (fun k => Htotal k s) * (2 * ((7 : ℕ).choose t : ℤ))

/-- Weighted sum of pure contributions across a strip of widths. -/
@[expose] def pureStrip (s : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (15-2*s), weight s (s+d) * pureMass s (s+d)

/-- Weighted sum of mixed contributions across a strip of widths. -/
@[expose] def mixedStrip (q : ℂ) (s : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (15-2*s), weight s (s+d) * mixed q s (s+d)

theorem separate_strip {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (s : ℕ) (lo : 3 ≤ s) (hi : s ≤ 7) :
    strip q s = pureStrip s + mixedStrip q s := by
  unfold strip pureStrip mixedStrip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d _
  have st : s ≤ s+d := by omega
  have e : mass q s (s+d) = pureMass s (s+d) + mixed q s (s+d) := by
    rw [separate hq (by omega : 0 < s) st]
    have form := pure_formula lo hi st
    have self := pure_formula lo hi (le_refl s)
    rw [form,self]; rfl
  rw [e,mul_add]

theorem pure_four : pureStrip 4 = 24920 := by
  norm_num [pureStrip,Finset.sum_range_succ,weight,pureMass,aggregate,Htotal,Nat.choose]

theorem pure_five : pureStrip 5 = 73080 := by
  norm_num [pureStrip,Finset.sum_range_succ,weight,pureMass,aggregate,Htotal,Nat.choose]

theorem pure_six : pureStrip 6 = 66360 := by
  norm_num [pureStrip,Finset.sum_range_succ,weight,pureMass,aggregate,Htotal,Nat.choose]

theorem pure_seven : pureStrip 7 = 22176 := by
  norm_num [pureStrip,Finset.sum_range_succ,weight,pureMass,aggregate,Htotal,Nat.choose]

theorem through_pure {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10209528 + mixedStrip q 4 + mixedStrip q 5 +
      mixedStrip q 6 + mixedStrip q 7 := by
  rw [through_three hq,
    separate_strip hq 4 (by decide) (by decide), pure_four,
    separate_strip hq 5 (by decide) (by decide), pure_five,
    separate_strip hq 6 (by decide) (by decide), pure_six,
    separate_strip hq 7 (by decide) (by decide), pure_seven]
  ring

end RF.T41.Fourteen.Rows
