module

public import Cyc22EraseLiveDeck

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit)

/-- An ordered triple of layer keys. -/
structure Three where
  /-- First coordinate of an ordered key triple. -/
  a : Key
  /-- Second coordinate of an ordered key triple. -/
  b : Key
  /-- Third coordinate of an ordered key triple. -/
  c : Key

/-- Underlying key set of an ordered triple. -/
@[expose] def Three.keys (P : Three) : Finset Key := {P.a,P.b,P.c}

/-- Pairwise distinctness of the three keys. -/
abbrev Three.Proper (P : Three) : Prop := P.a ∉ ({P.b,P.c} : Finset Key) ∧ P.b ≠ P.c

/-- Coordinatewise negation of an ordered triple. -/
@[expose] def Three.neg (P : Three) : Three := ⟨-P.a,-P.b,-P.c⟩

/-- Four coefficients indexed by an ordered suit. -/
structure Four (K : Type) where
  /-- First coefficient in a suit-indexed vector. -/
  a : K
  /-- Second coefficient in a suit-indexed vector. -/
  b : K
  /-- Third coefficient in a suit-indexed vector. -/
  c : K
  /-- Fourth coefficient in a suit-indexed vector. -/
  d : K

variable {K : Type} [CommRing K]

/-- Weighted sum of values at the four keys of a suit. -/
@[expose] def dot (I : Suit) (z : Four K) (v : Key → K) :=
  z.a*v I.a + z.b*v I.b + z.c*v I.c + z.d*v I.d

/-- Four values of a function at the keys of a suit. -/
@[expose] def pack (I : Suit) (v : Key → K) : Four K := ⟨v I.a,v I.b,v I.c,v I.d⟩

theorem on_keys (I : Suit) (f : I.Proper) (z v : Key → K) :
    dot I (pack I z) v = ∑ i ∈ I.keys, v i*z i := by
  rw [I.total f]
  unfold dot pack
  ring

/-- Alternating product of three functions evaluated at three keys. -/
@[expose] def det (A B C : Key → K) (x y z : Key) :=
  A x*B y*C z + A y*B z*C x + A z*B x*C y -
    (A z*B y*C x + A y*B x*C z + A x*B z*C y)

/-- Vector of signed maximal minors of three rows on four keys. -/
@[expose] def cof (I : Suit) (A B C : Key → K) : Four K :=
  ⟨det A B C I.b I.c I.d, -det A B C I.a I.c I.d,
   det A B C I.a I.b I.d, -det A B C I.a I.b I.c⟩

theorem laplace (I : Suit) (z : Four K) (v A B C : Key → K)
    (a : dot I z A = 0) (b : dot I z B = 0) (c : dot I z C = 0) :
    dot I (cof I A B C) v * z.a = dot I z v * (cof I A B C).a := by
  calc
    _ = dot I z v * (cof I A B C).a - dot I z A * (cof I v B C).a +
        dot I z B * (cof I v A C).a - dot I z C * (cof I v A B).a := by
          simp only [dot,cof,det]
          ring
    _ = _ := by rw [a,b,c]; ring

theorem annihilate (I : Suit) (A B C : Key → K) :
    dot I (cof I A B C) A = 0 ∧ dot I (cof I A B C) B = 0 ∧ dot I (cof I A B C) C = 0 := by
  refine ⟨?_,?_,?_⟩ <;> simp only [dot,cof,det] <;> ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
