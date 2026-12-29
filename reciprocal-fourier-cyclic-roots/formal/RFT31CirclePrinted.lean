module

public import RFT31CircleRoot
public import RFT31CircleOffset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

theorem signed_heights : printedTest := by
  intro c d h l i k hc hd hi hk hs t ht
  have hv := reindex (s := 0) (c := c) ⟨by decide, hc⟩ hi
  have hx := reindex (s := 0) (c := d) ⟨by decide, hd⟩ hk
  have he : tested 0 (centered c h i) (centered d l k) := by
    intro z hz
    have hn := torsion_ne (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hz⟩)
    exact (read_pair hi hk hn).mp (hs z hz)
  rw [read_mates hi (torsion_ne ht), read_mates hk (torsion_ne ht)]
  exact torsion_circle _ _ hv hx he t ht

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
