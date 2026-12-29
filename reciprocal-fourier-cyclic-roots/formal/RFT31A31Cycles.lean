module

public import RFT31A31Dots

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

variable {η : ℂ}

private theorem term_at (h : η^13 = 1) (i k j : ℕ)
    (a : i*k%13 = j) (b : i*(13-k)%13 = 13-j) :
    rod31 (η^i) k = rod31 η j := by
  unfold rod31
  rw [rotate13 h i k, rotate13 h i (13-k), a, b]

private theorem turn_neg (y : ℂ) (i j : ℕ) (he : i+j=13) :
    rod31 y j = -rod31 y i := by
  unfold rod31
  rw [show 13-j=i by omega, show 13-i=j by omega]
  ring

/-- The six input columns, in their original order, land at signed
indices [1,2,3,4,5,6]. The next four rows expose the actual dilations. -/
theorem stride_one (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => rod31 (η^i) 1) = dots31 x (rod31 η) := by
  simp only [dots31]
  rw [term_at h 1 1 1 rfl rfl, term_at h 2 1 2 rfl rfl, term_at h 3 1 3 rfl rfl,
    term_at h 4 1 4 rfl rfl, term_at h 5 1 5 rfl rfl, term_at h 6 1 6 rfl rfl]

theorem stride_two (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => rod31 (η^i) 2) = dots31 (div2 x) (rod31 η) := by
  simp only [dots31]
  rw [term_at h 1 2 2 rfl rfl, term_at h 2 2 4 rfl rfl, term_at h 3 2 6 rfl rfl,
    term_at h 4 2 8 rfl rfl, term_at h 5 2 10 rfl rfl, term_at h 6 2 12 rfl rfl,
    turn_neg η 5 8 rfl, turn_neg η 3 10 rfl, turn_neg η 1 12 rfl]
  simp only [div2, map_neg]
  ring

theorem stride_three (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => rod31 (η^i) 3) = dots31 (div3 x) (rod31 η) := by
  simp only [dots31]
  rw [term_at h 1 3 3 rfl rfl, term_at h 2 3 6 rfl rfl, term_at h 3 3 9 rfl rfl,
    term_at h 4 3 12 rfl rfl, term_at h 5 3 2 rfl rfl, term_at h 6 3 5 rfl rfl,
    turn_neg η 4 9 rfl, turn_neg η 1 12 rfl]
  simp only [div3, map_neg]
  ring

theorem stride_four (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => rod31 (η^i) 4) = dots31 (div4 x) (rod31 η) := by
  simp only [dots31]
  rw [term_at h 1 4 4 rfl rfl, term_at h 2 4 8 rfl rfl, term_at h 3 4 12 rfl rfl,
    term_at h 4 4 3 rfl rfl, term_at h 5 4 7 rfl rfl, term_at h 6 4 11 rfl rfl,
    turn_neg η 5 8 rfl, turn_neg η 1 12 rfl, turn_neg η 6 7 rfl, turn_neg η 2 11 rfl]
  simp only [div4, map_neg]
  ring

theorem stride_five (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => rod31 (η^i) 5) = dots31 (div5 x) (rod31 η) := by
  simp only [dots31]
  rw [term_at h 1 5 5 rfl rfl, term_at h 2 5 10 rfl rfl, term_at h 3 5 2 rfl rfl,
    term_at h 4 5 7 rfl rfl, term_at h 5 5 12 rfl rfl, term_at h 6 5 4 rfl rfl,
    turn_neg η 3 10 rfl, turn_neg η 6 7 rfl, turn_neg η 1 12 rfl]
  simp only [div5, map_neg]
  ring

end RFT31.OriginalSix.Pilot
