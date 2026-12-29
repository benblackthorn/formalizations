module

public import RFT31A31Bits

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

theorem chi_two {t : ℂ} (h : t^13 = 1) : chi31 (t^2) = -chi31 t := by
  simp only [chi31, rotate13 h]
  change (t^2+t^11)-(t^4+t^9)+(t^6+t^7)+(t^8+t^5)-
    (t^10+t^3)-(t^12+t^1) = _
  ring

theorem chi_three {t : ℂ} (h : t^13 = 1) : chi31 (t^3) = chi31 t := by
  simp only [chi31, rotate13 h]
  change (t^3+t^10)-(t^6+t^7)+(t^9+t^4)+(t^12+t^1)-
    (t^2+t^11)-(t^5+t^8) = _
  ring

theorem chi_wing {t : ℂ} (h : t^13 = 1) :
    chi31 (t^4) = chi31 t ∧ chi31 (t^5) = -chi31 t ∧
    chi31 (t^6) = -chi31 t ∧ chi31 (t^12) = chi31 t := by
  have six : chi31 (t^6) = -chi31 t := by
    rw [show t^6 = (t^3)^2 from pow_mul t 3 2, chi_two (power13 h 3), chi_three h]
  refine ⟨?_,?_,six,?_⟩
  · rw [show t^4 = (t^2)^2 from pow_mul t 2 2, chi_two (power13 h 2),
      chi_two h, neg_neg]
  · have five : (t^6)^3 = t^5 := rotate13 h 6 3
    rw [← five, chi_three (power13 h 6), six]
  · rw [show t^12 = (t^6)^2 from pow_mul t 6 2, chi_two (power13 h 6), six, neg_neg]

theorem read_paley (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    -use31 η (totalBits S b) chi31 = scalar31 (paley S b) * chi31 η := by
  have mirror (i j : ℕ) (e : i+j=13) : chi31 (η^j) = chi31 (η^i) := by
    have inv : star (η^i) = (η^i)^12 := by
      simpa only [pow_one] using star_pair (i:=1) (j:=12) (power13 h i) (by decide) rfl
    rw [← star_pair h (by decide) e, inv]
    exact (chi_wing (power13 h i)).2.2.2
  obtain ⟨four,five,six,_⟩ := chi_wing h
  rw [use31, pair_sum31 (fun i => scalar31 (totalBits S b i)*chi31 (η^i))]
  rw [mirror 1 12 rfl, mirror 2 11 rfl, mirror 3 10 rfl, mirror 4 9 rfl,
    mirror 5 8 rfl, mirror 6 7 rfl, chi_two h, chi_three h, four, five, six, pow_one]
  simp only [paley, totalBits, map_neg, map_add, map_sub]
  ring

end RFT31.OriginalSix.Pilot
