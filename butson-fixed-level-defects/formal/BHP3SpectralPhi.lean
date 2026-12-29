module

public import BHP3SpectralUnpowered


public section

/- The eight spare special lines give Φ₅², with t the primitive fifth
root itself (not its half). This calculation uses no separability test. -/
namespace BHP3Rect.Spectrum
open Polynomial BHP3CRT.Cubic

variable {K : Type*} [CommRing K]

private theorem quartic {t : K} (ht : phi t = 0) (x : K) :
    (x-t^3)*(x-(t^2)^3)*(x-(t^3)^3)*(x-(t^4)^3) = phi x := by
  unfold phi at ht ⊢
  have h : t^5 = 1 := by linear_combination (t-1) * ht
  have e₂ : (t^2)^3 = t := by linear_combination t * h
  have e₃ : (t^3)^3 = t^4 := by linear_combination t^4 * h
  have e₄ : (t^4)^3 = t^2 := by linear_combination (t^2*(t^5+1)) * h
  have a : (x-t)*(x-t^4) = x^2 - (t+t^4)*x + 1 := by linear_combination h
  have b : (x-t^2)*(x-t^3) = x^2 - (t^2+t^3)*x + 1 := by linear_combination h
  have c : (t+t^4)*(t^2+t^3) = -1 := by linear_combination ht + (t+t^2) * h
  rw [e₂,e₃,e₄]
  calc
    _ = (x-t)*(x-t^4) * ((x-t^2)*(x-t^3)) := by ring1
    _ = _ := by
      rw [a,b]
      linear_combination -(x^3+x) * ht + x^2 * c

theorem linear_orbit {z : K} (hz : phi z = 0) :
    orbit z linearFactor = phi (X : K[X]) := by
  have hc : phi (C z : K[X]) = 0 := by
    unfold phi at hz ⊢
    simpa using congrArg (fun a : K => (C a : K[X])) hz
  unfold orbit linearFactor
  simp only [map_pow]
  exact quartic hc X

theorem phase_eq [IsDomain K] {χ : Phase K} (hn : χ.val 1 ≠ 1) :
    phi (χ.val 1) = 0 := by
  have he : (χ.val 1 - 1) * phi (χ.val 1) = 0 := by
    unfold phi
    linear_combination phase_five χ 1
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

theorem unpowered_phi [IsDomain K] {χ : Phase K} {d : K}
    (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) :
    (literal χ d 1).charpoly =
      (X-1)^19 * (X+1) * (phi (X : K[X]))^2 *
        (orbit (χ.val 1) (g (5*d)))^4 * (orbit (χ.val 1) (s (5*d)))^2 := by
  rw [unpowered hn hd, linear_orbit (phase_eq hn)]

end BHP3Rect.Spectrum
