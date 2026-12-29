module

public import BHP3SpectralSplit


public section

/- The trivial character and both character representatives before
transport. The scalar on the full rectangle remains d = 1/10. -/
namespace BHP3Rect.Spectrum
open Gauss Polynomial BHP3CRT.Cubic

variable {K : Type*} [CommRing K] {χ : Phase K} {d : K}

theorem half (hd : 10*d = 1) : 2*(5*d) = 1 := by linear_combination hd

private theorem trivial_cubic (hd : 10*d = 1) :
    g (5*d) 1 = (X-1)^2*(X+1) := by
  have he : 2 * C (5*d) = (1 : K[X]) := by
    simpa [map_ofNat] using congrArg (fun a : K => (C a : K[X])) (half hd)
  unfold g generic2
  rw [map_one]
  linear_combination (((X : K[X])-1)^2*(X+1)) * he

private theorem halve {G : Matrix Bits Bits K} {ν : Plane} {u : F}
    (hd : 10*d = 1) (he : ∀ i j, (2*d) * gaussian χ u ν i j = G i j) :
    block χ d u ν = (5*d) • G := by
  apply Matrix.ext
  intro i j
  change d * gaussian χ u ν i j = (5*d) * G i j
  rw [← he, ← mul_assoc, show 5*d*(2*d) = d by linear_combination d * hd]

variable [IsDomain K]

theorem trivial_factor (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) :
    (block χ d 1 0).charpoly = (X-1)^3*(X+1) := by
  have he : block χ d 1 0 = (5*d) • normal χ 0 := by
    apply Matrix.ext
    intro i j
    change d * gaussian χ 1 0 i j = (5*d) * normal χ 0 i j
    rw [evaluate χ hn (by decide : (1 : F)*1 = 1)]
    have hz : exponent 0 i j = 0 := by
      have hp (x : Plane) : pairing 0 x = 0 := by
        change (0 : F)*x.1 + 0*x.2 = 0
        rw [zero_mul,zero_mul,zero_add]
      simp [exponent,hp]
    rw [hz, mul_zero, χ.zero, normal, Matrix.of_apply, zero_mul, χ.zero]
    cases opposite i j <;> simp <;> ring1
  rw [he, (cubics χ 0 (half hd)).1, χ.zero, trivial_cubic hd]
  ring1

theorem representatives (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) {u v : F} (hu : u*v = 1) :
    (block χ d u (1,0)).charpoly = (X-1) * g (5*d) (χ.val v) ∧
    (block χ d u (3,1)).charpoly =
      (X-C ((χ.val v)^3)) * s (5*d) (χ.val v) := by
  rw [halve hd (first_entry χ hn d hd hu), halve hd (second_entry χ hn d hd hu)]
  exact cubics χ v (half hd)

end BHP3Rect.Spectrum
