module

public import Cyc22PaleyBandSixBalancedWave
public import Cyc22PaleyBandSixCubicCost
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Balanced

open Residues (squares)

theorem plus_placement (k l : F) : arcs (k+3*l) (6*l) plusKeys = X k l := by
  simp only [arcs,plusKeys,X,Finset.image_insert,Finset.image_singleton]
  have e : ∀ v : F, k+3*l+v*(6*l) = k+(3+v*6)*l := by intro v; ring
  rw [e 5,e 2,e 4,show (3:F)+5*6 = 0 by decide,show (3:F)+2*6 = 4 by decide,
    show (3:F)+4*6 = 5 by decide,zero_mul,add_zero]

theorem minus_placement (k l : F) : arcs (k+3*l) (6*l) minusKeys = Y k l := by
  simp only [arcs,minusKeys,Y,Finset.image_insert,Finset.image_singleton]
  have e : ∀ v : F, k+3*l+v*(6*l) = k+(3+v*6)*l := by intro v; ring
  rw [e (-4),e (-2),e (-5),show (3:F)+(-4)*6 = 1 by decide,
    show (3:F)+(-2)*6 = 2 by decide,show (3:F)+(-5)*6 = 6 by decide,one_mul]

theorem actual (q : C22ProjectiveRoot) (s k h l : F) (hh : h ≠ 0) (hl : l ≠ 0) :
    ∃ A B, ChannelsAt q (arcs s h squares) {s} (X k l) (Y k l) A B := by
  have hs := signed q s (k+3*l) h (6*l) hh (mul_ne_zero (by decide) hl)
  rw [plus_placement,minus_placement] at hs
  exact ⟨_,_,hs⟩

theorem positive (q : C22ProjectiveRoot) (u : Residues.Pool) (v : RowLabel) :
    (Residues.row u,rowMask v) ∈ live q := by
  obtain ⟨hu,ha,_⟩ := Residues.row_data u
  obtain ⟨hv,hc,hd⟩ := SixField.row_data v
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,?_⟩
  · change doubles (rowMask v) < bandMinority (Residues.row u) ∧
      bandMinority (Residues.row u) < bandMinority (rowMask v)
    have h := (split_numbers (Residues.row u)).1
    have g := (split_numbers (rowMask v)).1
    omega
  · obtain ⟨s,t,b⟩ := u
    obtain ⟨k,i⟩ := v
    obtain ⟨_,_,w⟩ := actual q s k _ _ (Residues.direction_ne t) (step_ne i)
    exact signed_positive w b false

end Balanced

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
