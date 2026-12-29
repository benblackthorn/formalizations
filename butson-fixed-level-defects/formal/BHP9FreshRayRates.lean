module

public import BHP9FreshRayAction
public import BHP9FreshMarked
public import BHP9ClockPhysical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import BHP9FreshOrder
import BHP9FreshScale
import BHP9FreshShort
import BHP9FreshGridLive
import BHP9ShortPacket
import BHP9ReturnedNoCell

public section

/- The signed sample uses Grid.probe in selected. The split inverse and
   the sample let rates_of_cells apply returned_no_cell. -/
namespace BHP9.Fresh.Scan.Gate
open BHP9.Packing
open BHP9.Packing.Place13 (Reads realPlace)

theorem scaled (hcell : CellsAtOrigin image) (j : Grid.N) :
    (sign j : ℂ) • visible (place j) (column j) =
      (6:ℂ)^(4+2*(Grid.word j).length) •
        rays H primitive powers balanced Grid.word Grid.station j := by
  have h := ordered j
  unfold BHP9.Fresh.Scan.Ordered at h
  rw [h, large_eq, active_eq, push_eq, fixed_ray hcell]

theorem selected (hcell : CellsAtOrigin image) (i j : Grid.N) :
    Co.ev (Grid.packet i j) =
      (6:ℂ)^(4+2*(Grid.word j).length) *
        rays H primitive powers balanced Grid.word Grid.station j
          (Grid.probe i).1 (Grid.probe i).2 := by
  rw [physical_slots]
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun M : Mat => M (Grid.probe i).1 (Grid.probe i).2) (scaled hcell j)

private theorem split_projected (v : Co) :
    (2:ℂ) * Co.ev v =
      (realPlace (Grid.projected false v) : ℂ) +
        (realPlace (Grid.projected true v) : ℂ) * Complex.I := by
  change (2:ℂ) * Co.ev v =
    (realPlace ⟨2*v.a+v.c, v.b⟩ : ℂ) +
      (realPlace ⟨v.b+2*v.d, v.c⟩ : ℂ) * Complex.I
  rw [BHP9.Packing.Place13.real_value, BHP9.Packing.Place13.real_value,
    Co.ev, z_two, z_three]
  unfold z BHP9.Printed.root
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Complex.ofReal_ofNat]
  ring

private theorem part (d : ℝ) (x : ℂ) (v : Co) (b : Bool)
    (h : (d:ℂ) * x = (realPlace (Grid.projected false v) : ℂ) +
        (realPlace (Grid.projected true v) : ℂ) * Complex.I) :
    d * (if b then x.im else x.re) = realPlace (Grid.projected b v) := by
  cases b
  · change d * x.re = realPlace (Grid.projected false v)
    simpa [Complex.mul_re] using congrArg Complex.re h
  · change d * x.im = realPlace (Grid.projected true v)
    simpa [Complex.mul_im] using congrArg Complex.im h

theorem signed_reads (hcell : CellsAtOrigin image) :
    Reads Grid.grid (sample (rays H primitive powers balanced Grid.word Grid.station)
      Grid.probe Grid.imag) := by
  intro i j
  let x := rays H primitive powers balanced Grid.word Grid.station j
    (Grid.probe i).1 (Grid.probe i).2
  change (Grid.den j : ℝ) * (if Grid.imag i then x.im else x.re) =
    realPlace (Grid.projected (Grid.imag i) (Grid.packet i j))
  apply part
  rw [← split_projected, selected hcell i j, Complex.ofReal_intCast]
  simp only [Grid.den, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, x]

end BHP9.Fresh.Scan.Gate

namespace BHP9.Fresh
open BHP9.Packing
open Filter
open scoped Real Topology

theorem rates_of_cells (hcell : Scan.Gate.CellsAtOrigin Scan.Gate.image) :
    (∀ r : ℕ, Fintype.card (Fin r → Site) = 6^r) ∧
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((Clock.realDim H r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Clock.Upper (Clock.jointDim H) ∧
    ∀ a : ∀ r, Fin r → Site, Clock.Bound H a ∧
      ∀ (q : ℕ) [NeZero q] (η : ℂ), 12 ∣ q → IsPrimitiveRoot η q →
        (∀ r : ℕ, Fintype.card (Fin r → Site × ZMod q) = (6*q)^r) ∧
        ∀ d : ∀ r, Fin r → Site × ZMod q, Clock.Bound (Clock.inflate q H η) d := by
  obtain ⟨tr,bad,ann⟩ := ShortTest.packet H primitive powers balanced (31296 : ℤ)
    (4/3) 1 (Or.inr ⟨rfl,rfl⟩) (one_pow 4) Scan.short_trace Scan.short_check
  refine returned_no_cell H primitive powers balanced six 31296 0 0 0
    ?_ rfl ?_ ?_ ?_ Grid.word Grid.station Grid.probe Grid.imag
    Grid.grid Grid.valid (Scan.Gate.signed_reads hcell) Grid.live
  · simpa only [Int.cast_zero, zero_mul, add_zero] using tr
  · norm_num
  · simpa only [neg_zero] using bad
  · simpa only [neg_zero] using ann

end BHP9.Fresh
