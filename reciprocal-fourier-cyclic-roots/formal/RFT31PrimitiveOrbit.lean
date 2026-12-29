module

public import RFT31PrimitiveSum
public import RFT31TurnOrbit
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

/-- The eight lifts are 1 modulo 3. The coefficients of the ternary
reference stay fixed even though its primitive label moves. -/
abbrev units20 : Finset ℕ := {1,43,7,49,31,13,37,19}

theorem lifts20 : ∀ a ∈ units20, a.Coprime (3*20) ∧ a % 3 = 1 := by decide

theorem cover20 : ∀ k ∈ prim20, units20.image (fun (a : ℕ) => (a : ZMod 20)*k) = prim20 := by
  decide

theorem trace20 (f : ZMod 20 → integers K) {k : ZMod 20} (hk : k ∈ prim20) :
    (∑ a ∈ units20, f ((a : ZMod 20)*k)) = ∑ j ∈ prim20, f j := by
  have hi : Set.InjOn (fun a : ℕ => (a : ZMod 20)*k) units20 :=
    Finset.card_image_iff.mp (by rw [cover20 k hk]; decide)
  rw [← Finset.sum_image hi,cover20 k hk]

theorem Excursion.average20 {B x v : ZMod 20 → ℂ}
    (H : Excursion ω B x v prim20) (D : Model K ω B) (hr : motions K (3*20))
    (hω : IsPrimitiveRoot ω 20) (hb : fixedOrder B 3) :
    ((tones ω v).card : integers K) * (∑ j ∈ prim20, readW D j) =
      ((160*(occupied v).card : ℕ) : integers K) := by
  have hh (a : ℕ) (ha : a ∈ units20) :
      (∑ k ∈ tones ω v, readW D ((a : ZMod 20)*k)) =
        ((20*(occupied v).card : ℕ) : integers K) := by
    obtain ⟨hc,hd⟩ := lifts20 a ha
    obtain ⟨f,hf⟩ := turn D hr hω hb a hc hd
    have he := congrArg f (H.integral_sum D hω hb)
    simpa only [map_sum,hf,map_natCast] using he
  calc
    _ = ∑ _ ∈ tones ω v, ∑ j ∈ prim20, readW D j := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ = ∑ k ∈ tones ω v, ∑ a ∈ units20, readW D ((a : ZMod 20)*k) :=
      Finset.sum_congr rfl fun _ hk => (trace20 _ (H.confined hk)).symm
    _ = ∑ _ ∈ units20, ((20*(occupied v).card : ℕ) : integers K) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hh
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,show units20.card = 8 by decide,← Nat.cast_mul,
        ← Nat.mul_assoc,show 8*20 = 160 by decide]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
