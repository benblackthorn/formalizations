module

public import RFT31SixSiteCount
public import RFT31SixSitePlace

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {I J K : Finset Site} {z : Site → ℂ} {u : ℂ}

theorem tooFew (v : Valuation ℂ Γ) (hv : v 2 < 1) (hu : u^3 = 1)
    (hc : I.card = 6) (hz : ∀ i ∈ I, z i ≠ 0)
    (hs : ∀ h, readGap I z h = oddTarget u h) : False := by
  obtain ⟨r⟩ := rangeExists (I := I) (z := z) v (Finset.card_pos.mp (by omega)) hz
  have hl (h : Site) :
      v (readGap I z h) ≤ 1 ∧ (h ∈ hard → 1 ≤ v (readGap I z h)) ∧
        (h ∈ needed → v 2 ≤ v (readGap I z h)) := by
    rw [hs]
    exact levels hv hu h
  have ht := ((hl 1).2.1 (by decide)).trans (sumBound r 1)
  have hd := sizesDiffer r hv ht
  obtain ⟨i,hi⟩ := topObserved r hc hd
  have he := le_antisymm (hi.symm.trans_le (hl i).1) ht
  have h8 : 8 ≤ (high r).card * (low r).card := by
    rw [show 8 = hard.card by decide]
    apply crossCount r hard zero_lt_one (fun h hh => (hl h).2.1 hh)
    intro p hp hn
    exact (belowTop r hp hn).trans_eq he
  obtain ⟨hf,h9⟩ := sixUsed r hc hd h8
  have h10 := crossCount r needed (positiveTwo v) (fun h hh => (hl h).2.2 hh)
    (elsewhere r hv hf)
  rw [show needed.card = 10 by decide] at h10
  omega

/-- No six nonzero complex constants, at any six occupied residues,
can be the putative odd-frequency block of A. -/
theorem sixSites : excluded := by
  intro u hu I z hc hz hs
  obtain ⟨B,h⟩ := placeAtTwo
  exact tooFew B.valuation h hu hc hz hs

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
