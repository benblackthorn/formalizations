module

public import Cyc22EraseLiveTwinBorder

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Tern (Three Four dot cof ray det focusR axisR point multiple
  read_neg read_focus read_axis read_point read_multiple)
open Deck (Suit Character Roll spin value rollBy read_diff read_add read_roll read_spin)

variable {K : Type} [CommRing K] {u : Key → K}

/-- Integer coefficient version of the two-position band comparison. -/
@[expose] def bandR (H : Suit) (T : Three) (x y i : Key) : Roll :=
  multiple 2 (rollBy (focusR T.neg H (-x)) (x*i) + rollBy (focusR T.neg H (-y)) (y*i)) -
  multiple 11 (point H (axisR T.neg H) i)

theorem read_band (hu : Character u) (H : Suit) (T : Three) (x y i : Key) :
    value u (bandR H T x y i) = band u H T x y i := by
  simp only [bandR,read_diff,read_multiple,Int.cast_ofNat,read_add,read_roll hu,
    read_focus hu,read_point,read_axis hu,band,spot,ray]
  ring

/-- Cyclic minor from two character rows and a third coefficient row. -/
@[expose] def minorR (p : Two) (g : Key → Roll) (x y z : Key) : Roll :=
  rollBy (g z) (p.a*x+p.b*y) + rollBy (g x) (p.a*y+p.b*z) + rollBy (g y) (p.a*z+p.b*x) -
  (rollBy (g x) (p.a*z+p.b*y) + rollBy (g z) (p.a*y+p.b*x) + rollBy (g y) (p.a*x+p.b*z))

theorem read_minor (hu : Character u) (p : Two) (g : Key → Roll) (x y z : Key) :
    value u (minorR p g x y z) = det (ray u p.a) (ray u p.b) (fun j => value u (g j)) x y z := by
  have add (a b : Key) : u (a+b) = u a*u b := hu a b
  simp only [minorR,read_diff,read_add,read_roll hu,add,det,ray]
  ring

/-- Signed cyclic cofactors associated with the front band comparison. -/
@[expose] def vectorR (a : Row) (I H : Suit) : Four Roll :=
  let m := minorR a.p (bandR H (star a a.m.c) a.m.a a.m.b)
  ⟨m I.b I.c I.d,-m I.a I.c I.d,m I.a I.b I.d,-m I.a I.b I.c⟩

theorem read_vector (hu : Character u) (a : Row) (I H : Suit) :
    Tern.decode u (vectorR a I H) = vector u a I H := by
  simp only [vectorR,Tern.decode,read_neg,read_minor hu,read_band hu,vector,cof,front]

/-- Convolution pairing of four coefficient arrays with a row on a suit. -/
@[expose] def addR (I : Suit) (z : Four Roll) (v : Key → Roll) : Roll :=
  spin z.a (v I.a) + spin z.b (v I.b) + spin z.c (v I.c) + spin z.d (v I.d)

theorem read_addR (hu : Character u) (I : Suit) (z : Four Roll) (v : Key → Roll) :
    value u (addR I z v) = dot I (Tern.decode u z) (fun j => value u (v j)) := by
  simp only [addR,read_add,read_spin hu,dot,Tern.decode]

/-- Cyclic coefficient residual against the back band comparison. -/
@[expose] def signedR (a : Row) (I H : Suit) :=
  addR I (vectorR a I H) (bandR H (star a a.m.a) a.m.b a.m.c)

theorem read_signed (hu : Character u) (a : Row) (I H : Suit) :
    value u (signedR a I H) = residual u a I H := by
  simp only [signedR,read_addR hu,read_vector hu,read_band hu,residual,back]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
