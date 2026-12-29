module

public import RFT31LastBits
public import RFT31LastNormalize
public import RFT31LastRelabel
public import RFT31HalfPrinted

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem ramified_safe (h : pass29) (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : IsPrimitiveRoot t m) (hd : 13 ∣ m) (hn : m ∣ 156 ∨ m ∣ 390)
    {r : ℕ} : ¬obstruction (individual i b u ω t) S r := by
  obtain ⟨ξ,j,z,hξ,hu',ht'⟩ := normalize hu ht hd hn
  intro he
  obtain ⟨T,hT⟩ := relabel hw (normal_fourier hξ) he
  rw [← hu', ← ht'] at hT
  exact normalized_safe hξ (h i j z) hT

theorem complete_if_pass (h : pass29) : outside29 := by
  intro i b u ω t m hu hw hm ht hn
  refine profile_fibre hu hw (ht.ne_zero hm.ne') i b ?_
  intro S r he
  rcases restrict_orders i (!b) u ω t m hu hw hm ht S r he with hd | ⟨hd,hh⟩
  · exact hn ((ht.pow_eq_one_iff_dvd 12).mpr hd)
  · exact ramified_safe h hu hw ht hd hh he

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
