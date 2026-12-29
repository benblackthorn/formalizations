module

public import RFT31CubeStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

/-- Single supported term with a specified integer coefficient and phase. -/
noncomputable abbrev singleton (s : ℕ) (a : ℤ) (z : ℂ)
    (hz : z ^ (3 ^ (s+1)) = 1) : Packet s where
  Label := Unit
  support := {()}
  coeff := fun _ => a
  phase := fun _ => z
  roots := fun _ _ => hz

/-- Single term with the given integer coefficient and unit phase. -/
noncomputable abbrev scalar (s : ℕ) (a : ℤ) : Packet s :=
  singleton s a 1 (one_pow _)

/-- Disjoint sum of two indexed packets. -/
noncomputable abbrev add (e f : Packet s) : Packet s where
  Label := e.Label ⊕ f.Label
  support := e.support.disjSum f.support
  coeff := Sum.elim e.coeff f.coeff
  phase := Sum.elim e.phase f.phase
  roots := by
    intro i hi
    cases i with
    | inl j => exact e.roots j (Finset.inl_mem_disjSum.mp hi)
    | inr j => exact f.roots j (Finset.inr_mem_disjSum.mp hi)

/-- Product packet with pairs of labels and multiplied coefficients and phases. -/
noncomputable abbrev product (e f : Packet s) : Packet s where
  Label := e.Label × f.Label
  support := e.support ×ˢ f.support
  coeff := fun p => e.coeff p.1 * f.coeff p.2
  phase := fun p => e.phase p.1 * f.phase p.2
  roots := by
    intro i hi
    obtain ⟨h, k⟩ := Finset.mem_product.mp hi
    rw [mul_pow, e.roots _ h, f.roots _ k, one_mul]

/-- Packet with the complex conjugates of the original phases. -/
noncomputable abbrev conjugate (e : Packet s) : Packet s where
  Label := e.Label
  support := e.support
  coeff := e.coeff
  phase := fun i => (starRingEnd ℂ) (e.phase i)
  roots := by
    intro i hi
    rw [← map_pow, e.roots i hi, map_one]

/-- Product of a packet and its conjugate. -/
noncomputable abbrev square (e : Packet s) : Packet s := product e (conjugate e)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
