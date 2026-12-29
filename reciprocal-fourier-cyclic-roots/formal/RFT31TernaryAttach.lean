module

public import RFT31TernaryStatement
public import RFT31MinorPair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {ω : ℂ} {A B x : ZMod n → ℂ}

theorem reverse_pair (hm : mating A B) : mating B A := by
  intro h hh
  rw [add_comm]
  exact hm h hh

theorem from_rigid (hω : IsPrimitiveRoot ω n) (ha : fixedOrder A 3)
    (hb : fixedOrder B 3) (hm : mating A B) (hr : rigid ω B) :
    controlled (mateFibre A) 0 3 := by
  rw [mate_equal hω (fixed_torsion ha) (fixed_torsion hb) hm]
  apply controls hb.1
  intro x hx
  obtain ⟨h0, ht, he⟩ := hx
  exact actual_certificate hb ht h0 (same_relation hω he) (hr x ht he)

theorem symmetrize (h : ∀ (m : ℕ) [NeZero m], m ≤ 44 → atLength m) : through44 := by
  intro m inst hm v w hv hw hp
  exact ⟨h m hm v w hv hw hp, h m hm w v hw hv (reverse_pair hp)⟩

theorem qualitative (h : through44) : ternaryBullet := by
  intro m inst hm v w hv hw hp
  obtain ⟨b,c⟩ := h m hm v w ⟨by decide, hv⟩ ⟨by decide, hw⟩ hp
  exact ⟨b.1,c.1⟩

theorem singleton : atLength 1 := by
  intro v w hv hw hp
  apply controls hw.1
  intro z hz
  exact Indexed.singleton hz.1 0 3

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
