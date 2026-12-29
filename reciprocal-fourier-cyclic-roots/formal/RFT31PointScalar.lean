module

public import RFT31PointStatement
import RFT31FifthConstant

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {f : ℂ → ℂ} {t : ℂ} {n : ℕ}

/-- If a finite power collapses an entry, then either its parameter
already lies in the corresponding group of order 12n or it is constant. -/
theorem freeze (h : monomial 6 f) (hu : ‖t‖ = 1)
    (ht : (t ^ n) ^ 12 ≠ 1) (hn : f t ^ n = 1) :
    ∀ s : ℂ, ‖s‖ = 1 → f s = f 1 := by
  obtain ⟨c,e,hc,hl,hr,he⟩ := h
  have hz : ((t ^ n) ^ e) ^ 6 = 1 := by
    calc
      _ = ((t ^ e) ^ n) ^ 6 := by rw [flipped t e n]
      _ = ((t ^ e) ^ 6) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
      _ = ((f t) ^ 6) ^ n := by rw [he t hu,mul_pow,hc,one_mul]
      _ = ((f t) ^ n) ^ 6 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
      _ = 1 := by rw [hn,one_pow]
  have h0 := forceExponent ht hl hr hz
  intro s hs
  rw [he _ hs,he _ norm_one,h0,zpow_zero,zpow_zero]

theorem nonperiodic (h : monomial 6 f) (hu : ‖t‖ = 1)
    (ht : ¬ IsOfFinOrder t) (hf : IsOfFinOrder (f t)) :
    ∀ s : ℂ, ‖s‖ = 1 → f s = f 1 := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  refine freeze h hu ?_ he
  intro ha
  apply ht
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n*12,Nat.mul_pos hn (by decide),by rw [pow_mul,ha]⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint
