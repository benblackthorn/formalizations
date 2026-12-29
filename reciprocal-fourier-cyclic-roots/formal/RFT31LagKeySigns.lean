module

public import RFT31LagKeyStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {a : ℤ} {e : Bool} {x y z u v w : Step}

theorem hueShear (h : shear a e x u) : hue u = hue x := by
  obtain ⟨h1,h2⟩ := h
  by_cases hx : x.rise = 0
  · rw [hx, mul_zero, sub_zero] at h2
    have hu : u.rise = 0 := by rw [h1, hx]; simp
    rw [hue, hue, ite_eq_left hu, ite_eq_left hx]
    omega
  · cases e <;> simp [hue, h1, hx]

theorem multiply (x y : ℤ) : (x % 12 * y) % 12 = (x * y) % 12 := by
  rw [Int.mul_emod, Int.mul_emod x y, Int.emod_emod]

theorem simplifyWedge (x y : Step) :
    wedge x y = ((x.tone * y.rise - y.tone * x.rise) * x.rise) % 3 := by
  have he : ((x.tone % 12) * y.rise - (y.tone % 12) * x.rise) % 12 =
      (x.tone * y.rise - y.tone * x.rise) % 12 := by
    rw [Int.sub_emod, multiply, multiply, ← Int.sub_emod]
  rw [wedge, he, multiply]
  omega

/-- The common shear cancels in the determinant. Reflection changes the
sign of the determinant AND the sign of the selected height difference. -/
theorem wedgeShear (h : shear a e x u) (k : shear a e y v) :
    wedge u v = wedge x y := by
  obtain ⟨h1,i,hi⟩ := h
  obtain ⟨k1,j,hj⟩ := k
  have hu : u.tone = x.tone + a*x.rise + 12*i := by omega
  have hv : v.tone = y.tone + a*y.rise + 12*j := by omega
  have he : (u.tone * v.rise - v.tone * u.rise) * u.rise =
      (x.tone * y.rise - y.tone * x.rise) * x.rise +
        12 * ((i * y.rise - j * x.rise) * x.rise) := by
    rw [hu,hv,h1,k1]
    cases e <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> ring
  rw [simplifyWedge, simplifyWedge, he]
  omega

theorem armShear (h : shear a e x u) (k : shear a e y v) : arm u v = arm x y := by
  rw [arm, arm, hueShear k, wedgeShear h k, wedgeShear k h]

theorem markShear (h : shear a e x u) (k : shear a e y v) (l : shear a e z w) :
    mark u v w = mark x y z := by
  rw [mark, mark, hueShear k, armShear k h, armShear k l]

theorem markReverse (x y z : Step) : mark z y x = mark x y z := by
  rw [mark, mark, min_comm (arm y z), max_comm (arm y z)]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey
