module

public import RFT31RigidHistogram

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem all_colors {P : Phase → Prop} (h : ∀ i : Fin 9, P i.val) (d : Phase) : P d := by
  simpa only [ZMod.natCast_zmod_val] using h ⟨d.val, d.val_lt⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
