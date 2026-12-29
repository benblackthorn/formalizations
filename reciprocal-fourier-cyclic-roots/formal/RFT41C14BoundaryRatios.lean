module

public import RFT41C14BoundaryDigits

public section

/- At most five choices for each of two original, distinct short
   keys after sending the repeated and missing keys to 0 and 1.
   No mask list, count or rank condition is an input. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

attribute [local instance] RF.T41.Fourteen.primeSeven

private theorem five (t : K) (lo : t ≠ 0) (hi : t ≠ 1) :
    t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
  have e : t ∈ ({0,1,2,3,4,5,6}:Layer) := by
    rw [← show (Finset.univ:Layer) = {0,1,2,3,4,5,6} by decide]
    exact Finset.mem_univ _
  simpa [lo,hi] using e

private theorem placement (y z : K) (y0 : y ≠ 0) (y1 : y ≠ 1) (z0 : z ≠ 0)
    (z1 : z ≠ 1) (e : weight y + weight z = 0) :
    (y = 2 ∧ z = 4) ∨ (y = 4 ∧ z = 2) ∨
    (y = 6 ∧ z = 4) ∨ (y = 4 ∧ z = 6) := by
  rcases five y y0 y1 with rfl|rfl|rfl|rfl|rfl <;>
    rcases five z z0 z1 with rfl|rfl|rfl|rfl|rfl <;>
    revert e <;> decide

private theorem square_signs {x y : K} (e : x^2 = y^2) : x = y ∨ x = -y := by
  have t : (x-y)*(x-(-y)) = 0 := by
    calc
      _ = x^2-y^2 := by ring
      _ = 0 := sub_eq_zero.mpr e
  exact (mul_eq_zero.mp t).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem by_two (a b : K)
    (d : a^2*(((2:K)-1)^2-(4-1)^2)+b^2*(2^2-4^2) = 0) :
    b = 2*a ∨ b = -(2*a) := by
  apply square_signs
  rw [show ((2:K)-1)^2-(4-1)^2 = -1 by decide,show (2:K)^2-4^2 = 2 by decide] at d
  apply sub_eq_zero.mp
  calc
    _ = 4*(a^2*(-1)+b^2*2) - 7*b^2 := by ring
    _ = 0 := by rw [d,show (7:K) = 0 by decide]; ring

private theorem by_three (a b : K)
    (d : a^2*(((6:K)-1)^2-(4-1)^2)+b^2*(6^2-4^2) = 0) :
    b = 3*a ∨ b = -(3*a) := by
  apply square_signs
  rw [show ((6:K)-1)^2-(4-1)^2 = 2 by decide,show (6:K)^2-4^2 = -1 by decide] at d
  apply sub_eq_zero.mp
  calc
    _ = -(a^2*2+b^2*(-1)) - 7*a^2 := by ring
    _ = 0 := by rw [d,show (7:K) = 0 by decide]; ring

theorem ratios (hq : IsPrimitiveRoot q 14) (p a n b y z : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (y0 : y ≠ 0) (y1 : y ≠ 1)
    (z0 : z ≠ 0) (z1 : z ≠ 1) (yz : y ≠ z)
    (eq : spikes q {y,z} p a n b = 0) :
    n = p ∧
      ((({y,z}:Layer) = {2,4} ∧ (b = 2*a ∨ b = -(2*a))) ∨
       (({y,z}:Layer) = {6,4} ∧ (b = 3*a ∨ b = -(3*a)))) := by
  obtain ⟨e,np,d⟩ := common_mid hq p a n b y z ha hb y0 y1 yz eq
  refine ⟨np,?_⟩
  have rev : a^2*((z-1)^2-(y-1)^2)+b^2*(z^2-y^2) = 0 := by
    calc
      _ = -(a^2*((y-1)^2-(z-1)^2)+b^2*(y^2-z^2)) := by ring
      _ = 0 := by rw [d,neg_zero]
  rcases placement y z y0 y1 z0 z1 e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,by_two a b d⟩
  · exact Or.inl ⟨by decide,by_two a b rev⟩
  · exact Or.inr ⟨rfl,by_three a b d⟩
  · exact Or.inr ⟨by decide,by_three a b rev⟩

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
