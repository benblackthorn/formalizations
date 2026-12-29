module

public import RFT31A32Dots

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

theorem eval_M32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η diagonal32 = value η (odd (mu32 (oddBits S b))) := by
  rw [bits_M32 S b h, use_M32 S b h, transport_M32 h, bank_odd]

/-- The scalar s acts on the whole mixed bank. Only the Paley scalar
changes sign relative to the A31 evaluation convention. -/
theorem eval_C32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) (s : ℚ) :
    scalar31 s * weighted31 S b η mixed32 =
      value η (lhs (s * (-paley S b)) (times s (nu32 (oddBits S b)))) := by
  rw [bits_C32 S b h, read_paley32 S b h, use_N32 S b h, transport_N32 h,
    bank_lhs, dots_times, map_mul]
  ring

theorem eval_plain32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η mixed32 =
      value η (lhs (-paley S b) (nu32 (oddBits S b))) := by
  rw [bits_C32 S b h, read_paley32 S b h, use_N32 S b h, transport_N32 h, bank_lhs]

theorem original_banks32 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) (S : Mask) (tgt : ℤ)
    {b : Slot} (hb : b ≠ 0) :
    let η := eta31 ω b
    let M := value η (odd (mu32 (oddBits S b)))
    let C := value η (lhs (-paley S b) (nu32 (oddBits S b)))
    let p := q^5
    let v := p^3*z
    residual p32A q ω z S tgt =
      (mass S tgt : ℂ) + skew31 p * (M + (v*C - v⁻¹*star C)) := by
  have h := (primitive_eta hω hb).pow_eq_one
  dsimp only
  rw [residual_A32 hq hω hz S tgt hb, eval_M32 S b h, eval_plain32 S b h]

end RFT31.OriginalSix.Pilot
