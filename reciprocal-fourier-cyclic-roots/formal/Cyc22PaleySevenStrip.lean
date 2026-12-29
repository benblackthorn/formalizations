module

public import Cyc22PaleySixFieldFace

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

/-- Six field values for a consecutive strip of sites. -/
structure Strip where
  /-- Field value at residue 4 in the six-position strip. -/
  p : F
  /-- Field value at residue 5 in the six-position strip. -/
  a : F
  /-- Field value at residue 6 in the six-position strip. -/
  b : F
  /-- Field value at residue 7 in the six-position strip. -/
  c : F
  /-- Field value at residue 8 in the six-position strip. -/
  d : F
  /-- Field value at residue 9 in the six-position strip. -/
  e : F

instance : DecidableEq Strip := by
  intro x y
  exact decidable_of_iff
    (x.p = y.p ∧ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d ∧ x.e = y.e)
    (by cases x; cases y; exact (Iff.of_eq (Strip.mk.injEq ..)).symm)

/-- Samples of the function at residues four through nine. -/
@[expose] def strip (f : F → F) : Strip := ⟨f 4,f 5,f 6,f 7,f 8,f 9⟩

/-- Linear extrapolation from the six strip entries to residue two. -/
@[expose] def Strip.two (s : Strip) : F :=
  21*s.p-70*s.a+105*s.b-84*s.c+35*s.d-6*s.e

/-- Linear extrapolation from the six strip entries to residue three. -/
@[expose] def Strip.three (s : Strip) : F :=
  6*s.p-15*s.a+20*s.b-15*s.c+6*s.d-s.e

/-- Linear extrapolation from the six strip entries to residue ten. -/
@[expose] def Strip.ten (s : Strip) : F :=
  -s.p+6*s.a-15*s.b+20*s.c-15*s.d+6*s.e

/-- Product of fifth powers of the two displacements from the given origin. -/
@[expose] def tone (h x : F) : F := (4-h)^5*(x-h)^5

/-- Condition that the field value be one or minus one. -/
abbrev IsSign (x : F) : Prop := x=1 ∨ x= -1

/-- Sign with minus one assigned to the true bit. -/
@[expose] def bitValue (s : Bool) : F := if s then -1 else 1

/-- Normalized strip starting at one with remaining signs given by bits. -/
@[expose] def bits (a b c d e : Bool) : Strip :=
  ⟨1,bitValue a,bitValue b,bitValue c,bitValue d,bitValue e⟩

/-- Strip whose six entries all equal one. -/
abbrev Flat (s : Strip) : Prop := s = strip (fun _ => 1)
/-- Constant strip or one of the two strips from endpoint tones. -/
abbrev BasicStrip (s : Strip) : Prop :=
  Flat s ∨ s = strip (tone 0) ∨ s = strip (tone 1)

theorem bit_exists {x : F} (h : IsSign x) : ∃ a : Bool, x = bitValue a := by
  rcases h with e|e
  · exact ⟨false,e⟩
  · exact ⟨true,e⟩

theorem strip_cases {f : F → F} (h : f 4 = 1) (g : ∀ i ∈ ({5,6,7,8,9} : Keys), IsSign (f i)) :
    ∃ a b c d e, strip f = bits a b c d e := by
  obtain ⟨a,ha⟩ := bit_exists (g 5 (by decide))
  obtain ⟨b,hb⟩ := bit_exists (g 6 (by decide))
  obtain ⟨c,hc⟩ := bit_exists (g 7 (by decide))
  obtain ⟨d,hd⟩ := bit_exists (g 8 (by decide))
  obtain ⟨e,he⟩ := bit_exists (g 9 (by decide))
  exact ⟨a,b,c,d,e,by rw [strip,bits,h,ha,hb,hc,hd,he]⟩

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
