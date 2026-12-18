module

public import ConductorDescent.Applications.NativeMoments

/-!
# Opposite quadratic moments have the same address

Among the two signs of a pair take the smaller integer in base
nineteen. If the first coordinate is zero the second ranges only
from zero through nine. Skip the missing nine values to number
the addresses consecutively from zero through 180.
-/

public section

namespace ConductorDescent.Nineteen

/-- The base-nineteen encoding of a pair of residues. -/
@[expose]
def encoded (x y : ZMod 19) : ℕ := x.val * 19 + y.val

/-- Quotient by simultaneous negation, with consecutive indices. -/
@[expose]
def address (x y : ZMod 19) : ℕ :=
  let m := min (encoded x y) (encoded (-x) (-y))
  if m < 10 then m else m - 9

/-- The address of the two chosen quadratic moments. -/
@[expose]
def zone (u : Word) : ℕ := address (moment u 2 0) (moment u 2 1)

/-- The compressed address before the gap is removed. -/
@[expose]
def expand (g : ℕ) : ℕ := if g < 10 then g else g + 9

theorem address_neg (x y : ZMod 19) : address (-x) (-y) = address x y := by
  simp only [address, neg_neg, min_comm (encoded (-x) (-y))]

theorem address_expand {g : ℕ} (hg : g < 181) :
    address (↑(expand g / 19)) (↑(expand g % 19)) = g := by
  have ht : ∀ i : Fin 181,
      address (↑(expand i / 19)) (↑(expand i % 19)) = i := by decide +kernel
  exact ht ⟨g, hg⟩

theorem Paired.zone_eq {u v : Word} (h : Paired u v) : zone u = zone v := by
  rw [zone, zone, h.quadratic, h.quadratic, address_neg]

end ConductorDescent.Nineteen
