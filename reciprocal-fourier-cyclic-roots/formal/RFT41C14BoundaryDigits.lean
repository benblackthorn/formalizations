module

public import RFT41C14BoundarySpikes

public section

/- Only the second, third and fourth NECESSARY moments are used.
   We do not infer a complex relation from vanishing in ZMod 7. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

attribute [local instance] RF.T41.Fourteen.primeSeven

/-- Product of the variable and its predecessor. -/
@[expose] def weight (t : K) := t*(t-1)
/-- Linear interpolation between the two reference residues. -/
def middle (p n t : K) := -p*(t-1)+n*t
/-- Quadratic expression combining the squared interpolation and endpoint offsets. -/
def expr (p a n b t : K) := 3*middle p n t ^ 2 + a^2*(t-1)^2 + b^2*t^2

theorem digit_two (p a n b t : K) :
    box 2 p a n b t = 8*a*b*weight t := by
  unfold box mix weight
  ring

theorem digit_three (p a n b t : K) :
    box 3 p a n b t = 24*a*b*weight t * middle p n t := by
  unfold box mix weight middle
  ring

private theorem fourth (u x y : K) :
    ((u+x+y)^4 - (u+x-y)^4) - ((u-x+y)^4 - (u-x-y)^4) =
    16*x*y*(3*u^2+x^2+y^2) := by ring

theorem digit_four (p a n b t : K) :
    box 4 p a n b t = 16*a*b*weight t * expr p a n b t := by
  have E (c d : K) : mix p c n d t = middle p n t+c*(t-1)+d*t := by
    unfold mix middle
    ring
  unfold box
  simp only [E,neg_mul,← sub_eq_add_neg]
  rw [fourth]
  unfold expr weight
  ring

theorem common_mid (hq : IsPrimitiveRoot q 14) (p a n b y z : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (y0 : y ≠ 0) (y1 : y ≠ 1) (yz : y ≠ z)
    (eq : spikes q {y,z} p a n b = 0) :
    weight y + weight z = 0 ∧ n = p ∧
    a^2*((y-1)^2-(z-1)^2)+b^2*(y^2-z^2) = 0 := by
  have D := spike_digit hq p a n b y z yz eq
  have A := D 2 (by decide) (by decide)
  have B := D 3 (by decide) (by decide)
  have C := D 4 (by decide) (by decide)
  rw [digit_two,digit_two,← mul_add] at A
  have w := (mul_eq_zero.mp A).resolve_left (mul_ne_zero (mul_ne_zero (by decide) ha) hb)
  have wy : weight y ≠ 0 := mul_ne_zero y0 (sub_ne_zero.mpr y1)
  have wz : weight z = -weight y := by
    rw [← zero_sub]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans w)
  have same : n = p := by
    rw [digit_three,digit_three,wz] at B
    have r : (24*a*b*weight y)*(y-z)*(n-p) = 0 := by
      calc
        _ = 24*a*b*weight y * middle p n y + 24*a*b*(-weight y) * middle p n z :=
          by unfold middle; ring
        _ = 0 := B
    exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha) hb) wy)
        (sub_ne_zero.mpr yz)))
  refine ⟨w,same,?_⟩
  rw [digit_four,digit_four,wz,same] at C
  have f : (16*a*b*weight y)*(a^2*((y-1)^2-(z-1)^2)+b^2*(y^2-z^2)) = 0 := by
    calc
      _ = 16*a*b*weight y * expr p a p b y + 16*a*b*(-weight y) * expr p a p b z :=
        by unfold expr middle; ring
      _ = 0 := C
  exact (mul_eq_zero.mp f).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha) hb) wy)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
