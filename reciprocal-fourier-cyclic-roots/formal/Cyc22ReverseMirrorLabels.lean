module

public import Cyc22ReverseMirrorHoles

/-! The inverse site map uses the chosen larger colour, not a colour quotient. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming keys_ext → shore_ext

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TwoDouble.Seed

attribute [local instance] primeFact

/-- Parity label and an associated subset of residues. -/
abbrev Part := Fin 2 × Keys
/-- Row and column parameters for the reflected configuration. -/
abbrev Mark := Part × Part

/-- Exchange the two parity labels. -/
@[expose] def otherBit (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

theorem colour_ne (s : Fin 2) : s ≠ otherBit s := by
  by_cases h : s = 0 <;> simp [otherBit,h]

/-- Assemble two layers in the order determined by the parity tag. -/
@[expose] def taggedShore (s : Fin 2) (M N : Keys) : Shore :=
  if s = 0 then make M N else make N M

theorem tag_read {s t : Fin 2} (hr : s ≠ t) (M N : Keys) :
    keys (taggedShore s M N) s = M ∧ keys (taggedShore s M N) t = N := by
  rcases parity_pair hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [taggedShore,make_zero,make_one]

theorem tag_build {s t : Fin 2} {U : Shore} {M N : Keys}
    (hr : s ≠ t) (hm : M = keys U s) (hn : N = keys U t) : taggedShore s M N = U := by
  obtain ⟨h,g⟩ := tag_read hr M N
  have h' := h.trans hm
  have g' := g.trans hn
  rcases parity_pair hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact shore_ext h' g'
  exact shore_ext g' h'

/-- Row mask built from the missing positions and their symmetric pattern. -/
@[expose] noncomputable def buildRow (p : Part) : Shore :=
  taggedShore p.1 (p.2 ∪ stencil p.2 rowFour)ᶜ (stencil p.2 rowFour)

/-- Column mask built from the visible pattern and the given pair. -/
@[expose] noncomputable def buildCol (p : Part) : Shore :=
  taggedShore p.1 (stencil p.2 visible)ᶜ p.2

/-- Combine the reconstructed row and column masks. -/
@[expose] noncomputable def encode (p : Mark) : Masks := (buildRow p.1,buildCol p.2)

/-- Read the five-position row parity and missing residues. -/
@[expose] def readRow (U : Shore) : Part :=
  (if (keys U 0).card = 5 then 0 else 1,(keys U 0 ∪ keys U 1)ᶜ)

/-- Read the eight-position column parity and the smaller column layer. -/
@[expose] def readCol (V : Shore) : Part :=
  if (keys V 0).card = 8 then (0,keys V 1) else (1,keys V 0)

/-- Recover the row and column parameters from the mask pair. -/
@[expose] def decode (p : Masks) : Mark := (readRow p.1,readCol p.2)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
