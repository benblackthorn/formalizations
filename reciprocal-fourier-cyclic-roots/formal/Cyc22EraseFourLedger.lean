module

public import Cyc22EraseFourPanel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Each summand uses the two actual exponent lists in the same order.
Weights are products, never reciprocals in a chosen chart. -/
structure Ticket where
  /-- Vandermonde weight in the moment ticket. -/
  mass : F
  /-- First moment of the left exponent sums. -/
  shift : F
  /-- Left quadratic contribution to the moment ticket. -/
  H₂ : F
  /-- Right quadratic contribution to the moment ticket. -/
  I₂ : F
  /-- Left cubic contribution to the moment ticket. -/
  H₃ : F
  /-- Right cubic contribution to the moment ticket. -/
  I₃ : F

/-- Ticket of weighted invariants contributed by one exponent triple. -/
@[expose] def rowTerm (x y z : Key) : Ticket :=
  let u := L x y z
  let w := R x y z
  let k := shares u w
  ⟨k, k*u.sum, k*u.second, k*w.second, k*u.third, k*w.third⟩

/-- Componentwise addition of the six ticket entries. -/
@[expose] def plus (p q : Ticket) : Ticket :=
  ⟨p.mass+q.mass,p.shift+q.shift,p.H₂+q.H₂,p.I₂+q.I₂,p.H₃+q.H₃,p.I₃+q.I₃⟩

/-- Combined ticket of the four triples of a slice. -/
@[expose] def tally (r s t u : Key) : Ticket :=
  plus (plus (plus (rowTerm r s t) (rowTerm r s u)) (rowTerm r t u)) (rowTerm s t u)

/-- Linear jet expression in the point sums and the ticket mass and shift. -/
@[expose] def linear (p : Ticket) (h i : Points F) :=
  30 * (6*i.sum*p.mass + (h.sum-i.sum)*p.shift)

/-- Ticket pairing with the two quadratic point invariants. -/
@[expose] def quad (p : Ticket) (h i : Points F) := p.H₂*h.second + p.I₂*i.second
/-- Ticket pairing with the two cubic point invariants. -/
@[expose] def cube (p : Ticket) (h i : Points F) := p.H₃*h.third + p.I₃*i.third

/-- Four coefficient identities in terms of the leading factor and weighted invariants. -/
structure Pencil (d : Digit F) (p : Ticket) (h i : Points F) : Prop where
  zero : d.k₀ = leader h i * p.mass
  one : 4*d.k₁ = leader h i * linear p h i
  two : h.sum = i.sum →
    32*d.k₂ = leader h i * ((180*i.sum)^2*p.mass + 60*quad p h i)
  three : h.sum = i.sum →
    384*d.k₃ = leader h i * ((180*i.sum)^3*p.mass +
      180*(180*i.sum)*quad p h i + 10800*cube p h i)

theorem record (v j l a b d c x y z : Key) :
    Pencil (item v j l a b d c x y z) (rowTerm x y z) (labels v j l c) (labels a b d c) := by
  have eq := panel v j l a b d c x y z
  have key : (R x y z).sum = 6 - (L x y z).sum := by
    rw [← split_sum x y z]
    ring
  constructor
  · exact eq.zero
  · rw [eq.one]
    simp only [linear,rowTerm,key]
    ring
  · intro e
    rw [eq.two]
    simp only [quad,rowTerm,key,e]
    ring
  · intro e
    rw [eq.three]
    simp only [quad,cube,rowTerm,key,e]
    ring

theorem Pencil.merge {d e : Digit F} {p q : Ticket} {h i : Points F}
    (a : Pencil d p h i) (b : Pencil e q h i) : Pencil (join d e) (plus p q) h i := by
  constructor
  · simp only [join,a.zero,b.zero,plus]
    ring
  · change 4*(d.k₁+e.k₁) = _
    rw [mul_add,a.one,b.one]
    simp only [linear,plus]
    ring
  · intro t
    change 32*(d.k₂+e.k₂) = _
    rw [mul_add,a.two t,b.two t]
    simp only [quad,plus]
    ring
  · intro t
    change 384*(d.k₃+e.k₃) = _
    rw [mul_add,a.three t,b.three t]
    simp only [quad,cube,plus]
    ring

theorem ledger (v j l a b d c r s t u : Key) :
    Pencil (deckDigits F v j l a b d c r s t u) (tally r s t u)
      (labels v j l c) (labels a b d c) :=
  let E := record v j l a b d c
  (((E r s t).merge (E r s u)).merge (E r t u)).merge (E s t u)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
