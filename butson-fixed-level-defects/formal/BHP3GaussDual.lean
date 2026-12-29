module

public import BHP3GaussMotions


public section

/- Conjugation of offsets is computed on actual sites, including both
affine constants in y. Negative exponents are retained in the selector. -/
namespace BHP3Rect.Transport
open BHP3Rect.Gauss

/-- Negation of the plane coordinates under simultaneous reflection. -/
def incX : Plane ≃ Plane where
  toFun v := -v
  invFun v := -v
  left_inv := neg_neg
  right_inv := neg_neg

/-- Involution on translation vectors induced by exchanging rows and columns. -/
private def yMap (v : Plane) : Plane := (2*v.1+v.2,2*v.1-2*v.2)

private theorem invol (v : Plane) : yMap (yMap v) = v := by
  apply Prod.ext <;> simp only [yMap]
  · linear_combination v.1 * five_zero
  · linear_combination v.2 * five_zero

/-- Involutive plane transformation induced by exchanging the two axes. -/
def incY : Plane ≃ Plane where
  toFun := yMap
  invFun := yMap
  left_inv := invol
  right_inv := invol

/-- Linear action of the multiplier on offsets in the frequency plane. -/
private def dMap (v : Plane) : Plane := (v.1-v.2,-2*v.1-v.2)
/-- Inverse change of offsets for the multiplier action. -/
private def dInv (v : Plane) : Plane := (2*v.1-2*v.2,-4*v.1-2*v.2)

/-- Plane automorphism induced by the multiplier on both axes. -/
def incD : Plane ≃ Plane where
  toFun := dMap
  invFun := dInv
  left_inv v := by
    apply Prod.ext <;> simp only [dInv, dMap]
    · linear_combination v.1 * five_zero
    · linear_combination v.2 * five_zero
  right_inv v := by
    apply Prod.ext <;> simp only [dInv, dMap]
    · linear_combination v.1 * five_zero
    · linear_combination v.2 * five_zero

/-- Action of reflection on Fourier frequencies. -/
@[expose] def dualX (ν : Plane) : Plane := -ν
/-- Transpose action on frequencies for the exchange of axes. -/
@[expose] def dualY (ν : Plane) : Plane := (2*ν.1+2*ν.2,ν.1-2*ν.2)
/-- Transpose action on frequencies for the simultaneous multiplier. -/
@[expose] def dualD (ν : Plane) : Plane := (ν.1-2*ν.2,-ν.1-ν.2)

/-- Compatibility of a site permutation with translations and the dual frequency map. -/
structure Routes (T : Site ≃ Site) (L : Plane ≃ Plane) (dual : Plane → Plane) : Prop where
  /-- Permuting after translation equals translation by the transformed vector after permuting. -/
  moved : ∀ v a, T (move v a) = move (L v) (T a)
  /-- The displacement transformation respects negation. -/
  neg : ∀ v, L (-v) = -L v
  /-- The dual frequency change is adjoint to the displacement map under the plane pairing. -/
  paired : ∀ ν v, pairing (dual ν) v = pairing ν (L v)

theorem reflection : Routes x incX dualX := by
  constructor
  · rintro v ⟨⟨p,s⟩,⟨q,t⟩⟩
    change ((p,-(s+r p v)),(q,-(t+c q v))) =
      ((p,-s+r p (-v)),(q,-t+c q (-v)))
    apply Prod.ext
    · change (p,-(s+r p v)) = (p,-s+r p (-v))
      suffices -(s+r p v) = -s+r p (-v) by rw [this]
      change -(s+r p v) = -s+r p (-v.1,-v.2)
      cases p <;> simp only [r] <;> ring1
    · change (q,-(t+c q v)) = (q,-t+c q (-v))
      suffices -(t+c q v) = -t+c q (-v) by rw [this]
      change -(t+c q v) = -t+c q (-v.1,-v.2)
      cases q <;> simp only [c] <;> ring1
  · intro v
    rfl
  · intro ν v
    change -ν.1*v.1 + -ν.2*v.2 = ν.1*(-v.1) + ν.2*(-v.2)
    ring1

theorem crossed : Routes y incY dualY := by
  constructor
  · rintro v ⟨⟨p,s⟩,⟨q,t⟩⟩
    apply Prod.ext
    · cases q
      · change (true,2*(t+v.2)) =
          (true,2*t+((2*v.1-2*v.2)-(2*v.1+v.2)))
        apply Prod.ext
        · rfl
        · change 2*(t+v.2) = 2*t+((2*v.1-2*v.2)-(2*v.1+v.2))
          linear_combination v.2 * five_zero
      · change (false,t+(2*v.1+v.2)+2) = (false,t+2+(2*v.1+v.2))
        rw [show t+(2*v.1+v.2)+2 = t+2+(2*v.1+v.2) by ring1]
    · cases p
      · change (true,s+v.1+1) =
          (true,s+1+(2*(2*v.1+v.2)+(2*v.1-2*v.2)))
        rw [show s+v.1+1 = s+1+(2*(2*v.1+v.2)+(2*v.1-2*v.2)) by
          linear_combination -(v.1) * five_zero]
      · change (false,3*(s+(v.2-v.1))+2) = (false,3*s+2+(2*v.1-2*v.2))
        rw [show 3*(s+(v.2-v.1))+2 = 3*s+2+(2*v.1-2*v.2) by
          linear_combination (v.2-v.1) * five_zero]
  · intro v
    change yMap (-v.1,-v.2) = (-(2*v.1+v.2),-(2*v.1-2*v.2))
    apply Prod.ext <;> simp only [yMap] <;> ring1
  · intro ν v
    change pairing (dualY ν) v = pairing ν (yMap v)
    simp only [pairing,dualY,yMap]
    ring1

theorem multiplier_route : Routes d incD dualD := by
  constructor
  · rintro v ⟨⟨p,s⟩,⟨q,t⟩⟩
    apply Prod.ext
    · cases p
      · change (true,2*(s+v.1)) = (true,2*s+((-2*v.1-v.2)-(v.1-v.2)))
        rw [show 2*(s+v.1) = 2*s+((-2*v.1-v.2)-(v.1-v.2)) by
          linear_combination v.1 * five_zero]
      · change (false,-(s+(v.2-v.1))) = (false,-s+(v.1-v.2))
        rw [show -(s+(v.2-v.1)) = -s+(v.1-v.2) by ring1]
    · cases q
      · change (true,2*(t+v.2)) = (true,2*t+(2*(v.1-v.2)+(-2*v.1-v.2)))
        rw [show 2*(t+v.2) = 2*t+(2*(v.1-v.2)+(-2*v.1-v.2)) by
          linear_combination v.2 * five_zero]
      · change (false,-(t+(2*v.1+v.2))) = (false,-t+(-2*v.1-v.2))
        rw [show -(t+(2*v.1+v.2)) = -t+(-2*v.1-v.2) by ring1]
  · intro v
    change dMap (-v.1,-v.2) = (-(v.1-v.2),-(-2*v.1-v.2))
    apply Prod.ext <;> simp only [dMap] <;> ring1
  · intro ν v
    change pairing (dualD ν) v = pairing ν (dMap v)
    simp only [pairing,dualD,dMap]
    ring1

end BHP3Rect.Transport
