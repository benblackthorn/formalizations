module

public import Cyc22PaleyBandSixToneSelection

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

namespace Residues

open Skew (node node_wave rot_mul)

/-- Signed combination of differences at the unit and triple arguments. -/
@[expose] def entry (f : F → ℂ) (e : ℂ) (i : F) : ℂ :=
  e * (f ((-1)*i) - f (1*i)) + (f ((-3)*i) - f (3*i))

variable (q : C22ProjectiveRoot) (z k h d : F) (e : ℂ)

theorem entry_wave (a r i : F) :
    entry (rotor q a) e i * rotor q a (r*i) =
      e * (rotor q a ((r-1)*i) - rotor q a ((r+1)*i)) +
        (rotor q a ((r-3)*i) - rotor q a ((r+3)*i)) := by
  rw [entry,add_mul,mul_assoc,sub_mul,sub_mul,rot_mul,rot_mul,rot_mul,rot_mul,
    show (-1)*i+r*i = (r-1)*i by ring,show 1*i+r*i = (r+1)*i by ring,
    show (-3)*i+r*i = (r-3)*i by ring,show 3*i+r*i = (r+3)*i by ring]

/-- Node with amplitude given by the rotor differences. -/
@[expose] def syllable (i : F) := node q z k h i (entry (rotor q (h*d)) e i)

/-- Sum of the five nodes indexed by nonzero squares. -/
@[expose] def word :=
  syllable q z k h d e 1 + syllable q z k h d e 3 + syllable q z k h d e 9 +
  syllable q z k h d e 5 + syllable q z k h d e 4

theorem word_wave (r : F) :
    ft q (word q z k h d e) (k+r*d) =
      capWave q (r*d*z) * response (rotor q (h*d)) e r := by
  simp only [word,syllable,ft_add,Pi.add_apply,node_wave,entry_wave,response,period]
  ring

theorem word_within : Within (arcs z h squares) (word q z k h d e) := by
  intro x hx
  by_contra hn
  have w (j : F) (hj : j ∈ squares) : syllable q z k h d e j x = 0 := by
    have hne : x ≠ z+j*h := fun e => hn (e.symm ▸ arc_mem z h hj)
    exact ite_eq_right hne
  apply hx
  simp only [word,Pi.add_apply,w 1 (by decide),w 3 (by decide),w 9 (by decide),
    w 5 (by decide),w 4 (by decide),add_zero]

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
