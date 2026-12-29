module

public import RFT31A31Reader

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

theorem evaluate_m (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η diagonal31 = value η (odd (mu31 (oddBits S b))) := by
  rw [bits_diagonal S b h, use_m S b h, transport_m h, bank_odd]

/-- Multiply the whole C bank by s, not the mass or just the odd part. -/
theorem evaluate_c (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) (s : ℚ) :
    scalar31 s * weighted31 S b η mixed31 =
      value η (lhs (s * paley S b) (times s (nu31 (oddBits S b)))) := by
  rw [bits_mixed S b h, read_paley S b h, use_n S b h, transport_n h, bank_lhs,
    dots_times, map_mul]
  ring

theorem evaluate_c_one (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η mixed31 =
      value η (lhs (paley S b) (nu31 (oddBits S b))) := by
  have ht (x : Six) : times 1 x = x := by cases x; simp [times]
  simpa only [map_one, one_mul, ht] using evaluate_c S b h 1

/-- Literal residual at every nonzero parameter. No field descent in this lemma. -/
theorem original_banks {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0)
    (S : Mask) (tgt : ℤ) {b : Slot} (hb : b ≠ 0) :
    let η := eta31 ω b
    let M := value η (odd (mu31 (oddBits S b)))
    let C := value η (lhs (paley S b) (nu31 (oddBits S b)))
    let v := q^3*z
    residual p31A q ω z S tgt =
      (mass S tgt : ℂ) + skew31 q * (M + (v*C - v⁻¹*star C)) := by
  have h := (primitive_eta hω hb).pow_eq_one
  dsimp only
  rw [residual_A31 hq hω hz S tgt hb, evaluate_m S b h, evaluate_c_one S b h]

end RFT31.OriginalSix.Pilot
