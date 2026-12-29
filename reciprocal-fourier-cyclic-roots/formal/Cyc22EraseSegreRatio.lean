module

public import Cyc22EraseSegreFamily

public section

/- Fix an original ordered pair (L,I) in the MOVING algebra
   with v F(L,I) = 1. Both independent gauge constants occur. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}

/-- Product of the selected nonzero wave and line entries. -/
abbrev gauges (c : Choice q k h w) : ℂ := wave q w c.L * h c.I
/-- Gauge product embedded in the ring and multiplied by the chosen scalar. -/
abbrev weight (c : Choice q k h w) (v : R) : R := algebraMap ℂ R (gauges c) * v

variable (m : SegreFamily q R) (c : Choice q k h w) (v : R)

/-- Slot assignment from a scaled Segre row, column and radial coordinate. -/
@[expose] def letters : Slot → R
  | .base => m.s
  | .radial => weight c v * m.g
  | .time i => algebraMap ℂ R (wave q w c.L) * v * m.F i c.I
  | .first j => algebraMap ℂ R (h c.I) * v * m.F c.L j
  | .second j => algebraMap ℂ R (h c.I) * v * m.H c.L j

variable {m c v}

theorem paired_slot (hv : v * m.F c.L c.I = 1) (i j : G) :
    m.letters c v (.time i) * m.letters c v (.first j) = weight c v * m.F i j := by
  calc
    _ = weight c v * (v * (m.F i c.I * m.F c.L j)) := by
      rw [letters,letters,weight,gauges,map_mul]
      ring
    _ = _ := by rw [m.minor,← mul_assoc v,hv,one_mul]

theorem mixed_slot (hv : v * m.F c.L c.I = 1) (i j : G) :
    m.letters c v (.time i) * m.letters c v (.second j) = weight c v * m.H i j := by
  calc
    _ = weight c v * (v * (m.F i c.I * m.H c.L j)) := by
      rw [letters,letters,weight,gauges,map_mul]
      ring
    _ = _ := by rw [m.mixed,← mul_assoc v,hv,one_mul]

theorem frequency_slot (hv : v * m.F c.L c.I = 1) (j : G) :
    fwd q (fun i => m.letters c v (.time i)) j * m.letters c v (.second j) =
      m.letters c v .radial * (-1 + m.s * algebraMap ℂ R (m.ν j)) := by
  calc
    _ = weight c v * fwd q (fun i => m.H i j) j := by
      rw [fwd,fwd,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,mixed_slot (c := c) hv,mul_left_comm]
    _ = _ := by rw [m.freq,← mul_assoc]; rfl

theorem annihilate_slot (m : SegreFamily q R) (c : Choice q k h w) (v : R) (i : G) :
    m.letters c v (.first i) + dual q (fun j => m.letters c v (.second j)) i = 0 := by
  calc
    _ = (algebraMap ℂ R (h c.I) * v) * (m.F c.L i + dual q (m.H c.L) i) := by
      rw [mul_add,dual,dual,Finset.mul_sum]
      simp only [letters]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm]
    _ = 0 := by rw [m.annihilate,mul_zero]

theorem weight_cancel (hv : v * m.F c.L c.I = 1) :
    m.F c.L c.I * (algebraMap ℂ R ((gauges c)⁻¹) * weight c v) = 1 := by
  have nz : gauges c ≠ 0 := mul_ne_zero c.nzX c.nzD
  change m.F c.L c.I * (algebraMap ℂ R ((gauges c)⁻¹) *
    (algebraMap ℂ R (gauges c) * v)) = 1
  rw [← mul_assoc (algebraMap ℂ R ((gauges c)⁻¹)),← map_mul,inv_mul_cancel₀ nz,map_one,
    one_mul,mul_comm,hv]

theorem radial_regular (hv : v * m.F c.L c.I = 1) (reg : RegularAt m.g) :
    RegularAt (m.letters c v .radial) := by
  intro x hz
  change weight c v * m.g * x = 0 at hz
  apply reg
  calc
    _ = (m.F c.L c.I * (algebraMap ℂ R ((gauges c)⁻¹) * weight c v)) *
        (m.g * x) := by rw [weight_cancel (c := c) hv,one_mul]
    _ = 0 := by rw [mul_assoc,mul_assoc,← mul_assoc (weight c v),hz,mul_zero,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
end
