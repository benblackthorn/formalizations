module

public import RFT31A31Weighted

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- An odd pair of thirteenth powers and the real quadratic-character sum. -/
@[expose] def rod31 (t : ℂ) (k : ℕ) : ℂ := t^k - t^(13-k)

/-- Signed sum pairing opposite nonzero powers modulo thirteen. -/
@[expose] def chi31 (t : ℂ) : ℂ :=
  (t^1 + t^12) - (t^2 + t^11) + (t^3 + t^10) + (t^4 + t^9) -
    (t^5 + t^8) - (t^6 + t^7)

/-- First linear combination of antisymmetric powers for family 31. -/
@[expose] def kernelM (t : ℂ) : ℂ := -2*rod31 t 1 + rod31 t 3 - rod31 t 4 - rod31 t 5
/-- Second linear combination of antisymmetric powers for family 31. -/
@[expose] def kernelN (t : ℂ) : ℂ := -2*rod31 t 2 + rod31 t 3 - rod31 t 4 + rod31 t 5

theorem times_square31 {t : ℂ} (h : t^13 = 1) :
    dBlock (t^2) + eBlock (t^2) = t^2+t^6+t^5+t^8+t^7+t^11 ∧
    qBlock (t^2) = t^4+t^10+t^12 ∧
    fBlock (t^2) = t+t^3+t^9 := by
  refine ⟨?_,?_,?_⟩
  · unfold dBlock eBlock
    linear_combination (t^5+t^7+t^11)*h
  · unfold qBlock
    ring
  · unfold fBlock
    linear_combination (t+t^3+t^9)*h

/-- Evaluating at the two signs uses one and the same squared node. -/
theorem extract_kernels {t : ℂ} (h : t^13 = 1) :
    diagonal31 t = kernelM t ∧ diagonal31 (-t) = -kernelM t ∧
    mixed31 t = -chi31 t - kernelN t ∧ mixed31 (-t) = -chi31 t + kernelN t := by
  obtain ⟨a,b,c⟩ := times_square31 h
  have s : star t = t^12 := by
    simpa only [pow_one] using star_pair (i:=1) (j:=12) h (by decide) rfl
  have m : diagonal31 t = kernelM t := by
    simp only [diagonal31, a, s, kernelM, rod31]
    linear_combination -(t+t^5+t^4+t^7+t^6+t^10)*h
  have r : dBlock (t^2)+eBlock (t^2) - (qBlock (t^2)+fBlock (t^2)) =
      -chi31 t := by
    rw [a,b,c,chi31]
    ring
  have n : (qBlock (t^2)-fBlock (t^2))*(t+star t) = kernelN t := by
    simp only [b,c,s,kernelN,rod31]
    linear_combination (t^3+t^9+t^11-t^2-t^8)*h
  refine ⟨m,?_,?_,?_⟩
  · rw [← m]
    simp only [diagonal31, neg_sq, star_neg]
    ring
  · rw [mixed31, r, n]
  · simp only [mixed31, neg_sq, star_neg, r]
    linear_combination n

theorem power13 {η : ℂ} (h : η^13 = 1) (i : ℕ) : (η^i)^13 = 1 := by
  rw [← pow_mul, Nat.mul_comm i 13, pow_mul, h, one_pow]

theorem rotate13 {η : ℂ} (h : η^13 = 1) (i k : ℕ) :
    (η^i)^k = η^((i*k)%13) := by
  rw [← pow_mul]
  symm
  calc
    _ = η^((i*k)%13) * (η^13)^((i*k)/13) := by simp [h]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

end RFT31.OriginalSix.Pilot
