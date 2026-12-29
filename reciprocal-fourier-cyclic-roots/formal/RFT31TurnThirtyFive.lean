module

import RFT31MinorPair
import RFT31TernaryOrigin
public import RFT31TurnPrime

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

theorem order35 : atLength 35 := by
  intro A B ha hb hm
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z 35 :=
    ⟨_,Complex.isPrimitiveRoot_exp 35 (by decide)⟩
  obtain ⟨E,he⟩ := build_field (3*35)
  obtain ⟨D⟩ := model he hz hb
  apply from_known_opposite hz D.base (fixed_torsion ha) hb hm (D.membership hz hb)
  exact prime_fold (d := 3) D he hz hb (zero_value_ternary hz ha hb hm)
    (by decide : Nat.Prime 7) (by decide : Nat.Prime 5) rfl
    (by decide) (by decide) (by decide) (by decide : 7 ∣ 5^3+1) (by decide) (by decide)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
