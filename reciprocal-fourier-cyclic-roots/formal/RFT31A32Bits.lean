module

public import RFT31A32Kernels

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

theorem bits_M32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η diagonal32 = use31 η (diff S b) kM32 := by
  rw [two_bits, use31]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,d,_⟩ := kernels32 (power13 h i.val)
  by_cases hi : i = 0
  · simp [hi]
  · simp only [ite_eq_right hi, a, d, diff, map_sub]
    ring

theorem bits_C32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η mixed32 =
      use31 η (totalBits S b) chi31 - use31 η (diff S b) kN32 := by
  rw [two_bits]
  unfold use31
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_,_,a,d⟩ := kernels32 (power13 h i.val)
  by_cases hi : i = 0
  · simp [hi]
  · simp only [ite_eq_right hi, a, d, diff, totalBits, map_add, map_sub]
    ring

theorem use_M32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    use31 η (diff S b) kM32 = dots31 (oddBits S b) (fun i => kM32 (η^i)) := by
  apply use_odd S b h
  intro t ht
  simp only [kM32, reverse_rod (k:=1) ht (by decide), reverse_rod (k:=3) ht (by decide),
    reverse_rod (k:=4) ht (by decide), reverse_rod (k:=5) ht (by decide)]
  ring

theorem use_N32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    use31 η (diff S b) kN32 = dots31 (oddBits S b) (fun i => kN32 (η^i)) := by
  apply use_odd S b h
  intro t ht
  simp only [kN32, reverse_rod (k:=1) ht (by decide), reverse_rod (k:=3) ht (by decide),
    reverse_rod (k:=4) ht (by decide), reverse_rod (k:=5) ht (by decide)]
  ring

theorem read_paley32 (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    use31 η (totalBits S b) chi31 = scalar31 (-paley S b) * chi31 η := by
  rw [map_neg]
  linear_combination -(read_paley S b h)

end RFT31.OriginalSix.Pilot
