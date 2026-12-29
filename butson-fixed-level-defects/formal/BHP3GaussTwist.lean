module

public import BHP3GaussPull

public section

/- Transport the ordered pair, not a minor computed in another basis.
After d it is (B₂,B₄), and the first letter is now B₂. -/
namespace BHP3Rect.Transport
open BHP3Rect.Gauss

/-- The site transformation multiplies every rectangle exponent by `s`. -/
@[expose] def Twists (T : Site ≃ Site) (s : F) : Prop :=
  ∀ a b, rect (T a) (T b) = s * rect a b

variable {K : Type*} [CommRing K] {T : Site ≃ Site} {s : F}

theorem Twists.letter (hs : Twists T s) (χ : Phase K) (b : K) (u : F) (f : Tape K) :
    pull T ((literal χ b u).mulVec f) =
    (literal χ b (s*u)).mulVec (pull T f) := by
  funext a
  change (∑ z : Site, literal χ b u (T a) z * f z) =
    ∑ z : Site, literal χ b (s*u) a z * f (T z)
  rw [← Equiv.sum_comp T (fun z => literal χ b u (T a) z * f z)]
  apply Finset.sum_congr rfl
  intro z _
  change b * χ.val (u * rect (T a) (T z)) * f (T z) =
    b * χ.val (s*u * rect a z) * f (T z)
  rw [hs a z, ← mul_assoc u s, mul_comm u s]

variable {χ : Phase K} {b : K} {ν : Plane} {u : F}

end BHP3Rect.Transport
