module

public import RFT31RatioStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

variable {A B : Time → Time → ℂ} {x y : Time → ℂ} {w : Time → ℂ}
  {ω u : ℂ} {s : Bool → ℂ}

theorem ratioForward (hw : ∀ k, w k ≠ 0)
    (hy : y ∈ fibre A B w 0) (he : tuple A B focus x = tuple A B focus y)
    (k : Time) : read A y k = ratio B x y (parity k) * read A x k := by
  have h : read A x k * read B (inverse x) (focus k) =
      read A y k * read B (inverse y) (focus k) := congrFun he k
  apply mul_right_cancel₀ (reverseNe hy (hw (focus k)))
  rw [← h]
  change _ = (read B (inverse x) (focus k) / read B (inverse y) (focus k) *
    read A x k) * read B (inverse y) (focus k)
  rw [mul_comm (_ / _),mul_assoc,div_mul_cancel₀ _ (reverseNe hy (hw (focus k)))]

theorem ratioReverse (hw : ∀ k, w k ≠ 0) (hx : x ∈ fibre A B w 0)
    (hy : y ∈ fibre A B w 0) (he : tuple A B focus x = tuple A B focus y)
    (k : Time) : read B (inverse x) k = ratio B x y (parity k) * read B (inverse y) k := by
  apply mul_left_cancel₀ (forwardNe hx (hw k))
  rw [← mul_assoc,mul_comm (read A x k) (ratio B x y (parity k)),
    ← ratioForward hw hy he k]
  exact (hx.2.2 k).trans (hy.2.2 k).symm

theorem blockTransport (ha : chart A) (hd : dual A B)
    (hr : ∀ k, read A y k = s (parity k) * read A x k) (b : Bool) :
    block y b = s b • block x b := by
  apply readsInjective hd
  funext k
  rw [read_scale,readBlock ha,readBlock ha]
  by_cases h : parity k = b
  · rw [ite_eq_left h,ite_eq_left h,hr k,h]
    ring
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

theorem carry (ha : chart A) (hb : chart B) (hd : dual A B)
    (hw : ∀ k, w k ≠ 0) (hx : x ∈ fibre A B w 0) (hy : y ∈ fibre A B w 0)
    (he : tuple A B focus x = tuple A B focus y) : transports x y (ratio B x y) :=
  fun b => ⟨blockTransport ha hd (ratioForward hw hy he) b,
    blockTransport hb (dualSwap hd) (ratioReverse hw hx hy he) b⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio
