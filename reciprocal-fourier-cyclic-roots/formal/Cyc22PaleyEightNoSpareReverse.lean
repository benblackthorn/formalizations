module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurGate

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FiveCut

variable {q : C22ProjectiveRoot} {W Y : Keys} {S B : Signal} {t : Quartet}

/-- Wave row at the negated evaluation argument. -/
abbrev inverseWave (q : C22ProjectiveRoot) (t : Quartet) (x : F) :=
  backRow q (slots t) x

/-- Fourier transform restricted to the four quartet slots. -/
abbrev projected (q : C22ProjectiveRoot) (S : Signal) (t : Quartet) :=
  ft q S ∘ slots t

theorem reverse_read (i : Indexed (slots t) W) (c : W.card = 4)
    (h : Within W (ft q S)) (x : F) :
    read (projected q S t) (inverseWave q t x) = 11*S x := by
  unfold projected inverseWave backRow
  rw [read_wave q i c h,ft_wave,← synth_ft q S x,synth]
  exact Finset.sum_congr rfl fun u _ => by rw [neg_mul,mul_comm x]

theorem projected_live (i : Indexed (slots t) W) (c : W.card = 4)
    (h : Within W (ft q S)) (v : S ≠ 0) : projected q S t ≠ 0 := by
  intro e
  apply v
  funext x
  have k := reverse_read i c h x
  rw [e] at k
  have z : 11*S x = 0 := by
    rw [← k]
    change (∑ j, inverseWave q t x j * (0:ℂ)) = 0
    simp
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

/-- Modulated sum of inverse wave rows over selected sites. -/
abbrev mixed (q : C22ProjectiveRoot) (t : Quartet) (Y : Keys) (d : F) :=
  ∑ x ∈ Y, capWave q (d*x) • inverseWave q t x

theorem mixed_read (i : Indexed (slots t) W) (c : W.card = 4)
    (h : Within W (ft q S)) (g : Within Y B)
    (r : ∀ x ∈ Y, S x = B x) (d : F) :
    read (projected q S t) (mixed q t Y d) = 11*ft q B d := by
  have j : ft q B d = ∑ x ∈ Y, B x * capWave q (d*x) := by
    rw [ft_wave]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    have z : B x = 0 := Classical.byContradiction fun e => hx (g x e)
    rw [z,zero_mul]
  rw [j,Finset.mul_sum]
  change (∑ j, mixed q t Y d j * projected q S t j) = _
  simp only [mixed,Finset.sum_apply,Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  change capWave q (d*x) * read (projected q S t) (inverseWave q t x) = _
  rw [reverse_read i c h,r x hx]
  ring

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
