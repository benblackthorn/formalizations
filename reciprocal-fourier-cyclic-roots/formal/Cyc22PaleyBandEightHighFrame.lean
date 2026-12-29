module

public import Cyc22PaleyBandEightHighCenter

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

/-- Frame drawn from an index and its certified nonzero step. -/
@[expose] def basis (i : Index) := draw (frameType i) i.1 (stepAt i) (stepAt_ne i)

theorem basis_points (i : Index) : (basis i).points = code i := by
  rcases i with ⟨k,⟨b,j⟩|⟨b,j⟩⟩ <;> rfl

theorem basis_origin (i : Index) : (basis i).total = 0 ↔ i.1 = 0 := by
  have h := draw_centre (frameType i) i.1 (stepAt i) (stepAt_ne i)
  change centre (basis i).points = i.1 at h
  rw [Panel.centre] at h
  rw [← h,mul_eq_zero,or_iff_right (by decide : (3:F) ≠ 0)]

theorem powers (p : Panel) (hs : p.total = 0) :
    moment p.points 2 = -2 * qa p ∧ moment p.points 3 = -3 * qb p := by
  have hc : centre p.points = 0 := by rw [Panel.centre,hs,mul_zero]
  unfold Panel.total at hs
  constructor
  · rw [moment,hc,p.sum]
    unfold qa
    linear_combination (p.a+p.b+p.c+p.d)*hs
  · rw [moment,hc,p.sum]
    unfold qb
    linear_combination ((p.a+p.b+p.c+p.d)^2 - 3*(p.a*p.b+p.a*p.c+p.a*p.d+
      p.b*p.c+p.b*p.d+p.c*p.d))*hs

/-- Restriction to the straight or gap frame types. -/
abbrev Mirror (t : Kind) : Prop := t = .straight ∨ t = .gap

/-- The two moment facts are transported along the original nonzero
scale. Neither assumes that the translated panel is already symmetric. -/
theorem basis_grade {i : Index} (h : (basis i).total = 0) :
    qa (basis i) ≠ 0 ∧ (qb (basis i) = 0 ↔ Mirror (frameType i)) := by
  obtain ⟨he,hf⟩ := powers (basis i) h
  have hm (n : ℕ) :
      moment (basis i).points n =
        (stepAt i)^n * moment (frameType i).frame.points n :=
    draw_moment _ _ _ _ n
  obtain ⟨ha,_,hb⟩ := (frameType i).calibration
  rw [hm] at he hf
  constructor
  · intro hn
    rw [hn,mul_zero] at he
    exact mul_ne_zero (pow_ne_zero _ (stepAt_ne i)) ha he
  · rw [Mirror,← hb]
    calc
      _ ↔ -3 * qb (basis i) = 0 := by
        rw [mul_eq_zero,or_iff_right (by decide : (-3:F) ≠ 0)]
      _ ↔ _ := by
        rw [← hf,mul_eq_zero,or_iff_right (pow_ne_zero _ (stepAt_ne i))]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
