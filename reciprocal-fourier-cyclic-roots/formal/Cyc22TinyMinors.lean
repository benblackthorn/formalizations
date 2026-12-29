module

public import Cyc22TinyParity

public section

noncomputable section
namespace Cyc22Tiny11
open scoped BigOperators Classical
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem apart {v w s t i j : F} (hs : s ≠ t) (hi : i ≠ j)
    (h : v-w = (s-t)*(i-j)) : v ≠ w := by
  intro e
  rcases mul_eq_zero.mp (h.symm.trans (sub_eq_zero.mpr e)) with u | u
  · exact hs (sub_eq_zero.mp u)
  · exact hi (sub_eq_zero.mp u)

/-- Swapping any two assigned columns changes the exponent. -/
private theorem cross (a b c x y z : F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Across (a*x+b*y+c*z) (a*x+b*z+c*y) (a*y+b*x+c*z) (a*z+b*y+c*x) :=
  ⟨apart bc yz (by ring),apart ab xy (by ring),apart ac xz (by ring)⟩

/-- Character entry on the eleven-element field at a product of two indices. -/
@[expose] def entry {R : Type} [CommRing R] (w : R) (a x : F) : R := power w (a*x)

/-- Two-row character determinant at a pair of columns. -/
@[expose] def twoRows {R : Type} [CommRing R] (w : R) (a b x y : F) : R :=
  entry w a x * entry w b y - entry w a y * entry w b x

/-- Ordered row keys a,b,c and column keys x,y,z; even minus odd. -/
@[expose] def threeRows {R : Type} [CommRing R] (w : R) (a b c x y z : F) : R :=
  (entry w a x * entry w b y * entry w c z +
   entry w a y * entry w b z * entry w c x +
   entry w a z * entry w b x * entry w c y) -
  (entry w a x * entry w b z * entry w c y +
   entry w a y * entry w b x * entry w c z +
   entry w a z * entry w b y * entry w c x)

namespace Place
variable {K : Type} [Field K] (P : Place K)

theorem single (a x : F) : entry P.z a x ≠ 0 := P.live_power _

theorem pair (a b x y : F) (ab : a ≠ b) (xy : x ≠ y) :
    twoRows P.z a b x y ≠ 0 := by
  have ne : a*x+b*y ≠ a*y+b*x := apart ab xy (by ring)
  have dis : Across (a*x+b*y) (a*y+b*x) (a*y+b*x) (a*y+b*x) := ⟨ne,ne,ne⟩
  intro van
  unfold twoRows entry at van
  have eq := sub_eq_zero.mp van
  rw [← P.plus,← P.plus] at eq
  exact P.separate _ _ _ _ _ _ dis dis dis (by rw [eq])

theorem triple (a b c x y z : F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    threeRows P.z a b c x y z ≠ 0 := by
  have h := cross a b c x y z ab ac bc xy xz yz
  have u := cross a b c y z x ab ac bc yz (Ne.symm xy) (Ne.symm xz)
  have v := cross a b c z x y ab ac bc (Ne.symm xz) (Ne.symm yz) xy
  intro van
  unfold threeRows entry at van
  have eq := sub_eq_zero.mp van
  simp only [← P.plus] at eq
  refine P.separate _ _ _ _ _ _ h ?_ ?_ eq
  · exact ⟨u.2.2,u.1,u.2.1⟩
  · exact ⟨v.2.1,v.2.2,v.1⟩

end Place
end Cyc22Tiny11
end
