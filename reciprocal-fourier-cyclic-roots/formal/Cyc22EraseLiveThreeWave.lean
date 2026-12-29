module

import Cyc22EraseFourWave
public import Cyc22EraseNarrowAdjacent
public import Cyc22EraseTripleTrace

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Restore the two signed layers at the actual positive Fourier entry q^(ij). -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
  renaming reduce → residue

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical
open RadialBlock Split.Dyad

/-- Ordered pair of third-wall residues. -/
abbrev Dyad := Triple.Dyad
/-- Ordered triple of third-wall residues. -/
abbrev Triad := Triple.Triad

/-- Even grid representative of a third-wall residue. -/
@[expose] def ev (x : Axis) : G := 12 * (x.val : G)
/-- Odd grid representative of a third-wall residue. -/
@[expose] def od (x : Axis) : G := ev x + 11
/-- Restriction of a grid function to the even lifts. -/
@[expose] def lo (f : G → ℂ) (x : Axis) := f (ev x)
/-- Restriction of a grid function to the odd lifts. -/
@[expose] def hi (f : G → ℂ) (x : Axis) := f (od x)
/-- Character transform on the third-wall residue axis. -/
@[expose] def beam (q : ℂ) (z : Axis → ℂ) (x : Axis) : ℂ :=
  ∑ j : Axis, chi q (x*j) * z j

theorem seats (f : G → ℂ) :
    (∑ k : G, f k) = (∑ x : Axis, f (ev x)) + ∑ x : Axis, f (od x) := by
  have cover : (Finset.univ : Finset G) =
      Finset.univ.image ev ∪ Finset.univ.image od := by decide
  have dis : Disjoint (Finset.univ.image ev) (Finset.univ.image od) := by
    rw [Finset.disjoint_left]
    decide
  have a : ∀ x y : Axis, ev x = ev y → x = y := by decide
  have b : ∀ x y : Axis, od x = od y → x = y := by decide
  have ae : Set.InjOn ev (↑(Finset.univ : Finset Axis)) := fun x _ y _ => a x y
  have be : Set.InjOn od (↑(Finset.univ : Finset Axis)) := fun x _ y _ => b x y
  rw [cover,Finset.sum_union dis,Finset.sum_image ae,Finset.sum_image be]

variable {q : ℂ}

theorem same_phase (hq : IsPrimitiveRoot q 22) (x y : Axis) :
    coeff q (ev x) (ev y) = chi q (x*y) := by
  have e : ∀ x y : Axis, ((ev x).val*(ev y).val)%22 = (12*(x*y).val)%22 := by decide
  rw [original_entry]
  change q^((ev x).val*(ev y).val) = (q^12)^(x*y).val
  rw [← pow_mul,residue hq ((ev x).val*(ev y).val),e,← residue hq]

theorem cross_phase (hq : IsPrimitiveRoot q 22) (x y : Axis) :
    coeff q (ev x) (od y) = chi q (x*y) := by
  have e : ∀ x y : Axis, ((ev x).val*(od y).val)%22 = (12*(x*y).val)%22 := by decide
  rw [original_entry]
  change q^((ev x).val*(od y).val) = (q^12)^(x*y).val
  rw [← pow_mul,residue hq ((ev x).val*(od y).val),e,← residue hq]

theorem left_phase (hq : IsPrimitiveRoot q 22) (x y : Axis) :
    coeff q (od x) (ev y) = chi q (x*y) := by
  have e : ∀ x : Axis, (ev x).val%2 ≠ 1 := by decide
  change coeff q (Narrow.buddy (ev x)) (ev y) = _
  rw [Narrow.flip hq,ite_eq_right (e y),same_phase hq]

theorem minus_phase (hq : IsPrimitiveRoot q 22) (x y : Axis) :
    coeff q (od x) (od y) = -chi q (x*y) := by
  have e : ∀ x : Axis, (od x).val%2 = 1 := by decide
  change coeff q (Narrow.buddy (ev x)) (od y) = _
  rw [Narrow.flip hq,ite_eq_left (e y),cross_phase hq]

theorem even_wave (hq : IsPrimitiveRoot q 22) (f : G → ℂ) (x : Axis) :
    wave q f (ev x) = beam q (lo f) x + beam q (hi f) x := by
  unfold wave
  rw [seats]
  simp only [same_phase hq,cross_phase hq,beam,lo,hi]

theorem odd_wave (hq : IsPrimitiveRoot q 22) (f : G → ℂ) (x : Axis) :
    wave q f (od x) = beam q (lo f) x - beam q (hi f) x := by
  unfold wave
  rw [seats]
  simp only [left_phase hq,minus_phase hq,neg_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg,beam,lo,hi]

theorem inverse_even (hq : IsPrimitiveRoot q 22) (f : G → ℂ) (x : Axis) :
    beam q (lo (wave q f)) (-x) = 11 * (lo f x + hi f x) := by
  have ee : ∀ x : Axis, -ev x = ev (-x) := by decide
  have oo : ∀ x : Axis, -od x = od (-x) := by decide
  have a := Narrow.back hq f (ev x)
  have b := Narrow.back hq f (od x)
  change wave q (wave q f) (-(ev x)) = lo f x * 22 at a
  change wave q (wave q f) (-(od x)) = hi f x * 22 at b
  rw [ee,even_wave hq] at a
  rw [oo,odd_wave hq] at b
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    _ = (beam q (lo (wave q f)) (-x) + beam q (hi (wave q f)) (-x)) +
        (beam q (lo (wave q f)) (-x) - beam q (hi (wave q f)) (-x)) := by ring
    _ = _ := by rw [a,b]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
