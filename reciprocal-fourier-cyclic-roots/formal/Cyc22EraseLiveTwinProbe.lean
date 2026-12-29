module

public import Cyc22EraseLiveTwinTrial

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Tern (Four Uniform dot ray flat pack at_dot read_zero)
open Split (component)
open Split.Dyad (chi chi_add)
open Deck (Roll value Suit Fields Character rollBy read_add read_roll)

variable {K : Type} [CommRing K] {u : Key → K}
    {q : ℂ} {X Y : Finset G} {I H : Suit} {a : Row} {h w : G → ℂ}

/-- Sum of four translated arrays with offsets given by one character row. -/
@[expose] def pulseR (I : Suit) (z : Four Roll) (x : Key) :=
  rollBy z.a (x*I.a) + rollBy z.b (x*I.b) +
  rollBy z.c (x*I.c) + rollBy z.d (x*I.d)

theorem pulse_image (hu : Character u) (I : Suit) (z : Four Roll) (x : Key) :
    value u (pulseR I z x) = dot I (Tern.decode u z) (ray u x) := by
  simp only [pulseR,read_add,read_roll hu,dot,Tern.decode,ray]

/-- Pairing of the front cofactor vector with a character row. -/
@[expose] def reflect (u : Key → K) (a : Row) (I H : Suit) (x : Key) :=
  dot I (vector u a I H) (ray u x)

/-- Cyclic array encoding the pairing with a character row. -/
@[expose] def reflectR (a : Row) (I H : Suit) (x : Key) :=
  pulseR I (vectorR a I H) x

theorem reflect_image (hu : Character u) (a : Row) (I H : Suit) (x : Key) :
    value u (reflectR a I H x) = reflect u a I H x := by
  rw [reflectR,pulse_image hu,read_vector hu,reflect]

/-- Usable front decomposition with a nonconstant first reflection array. -/
abbrev Pivot (a : Row) (I H : Suit) : Prop :=
  Usable a (star a a.m.c) a.m.a a.m.b ∧ ¬ Uniform (reflectR a I H a.m.a)

theorem on_rays (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    (good : Pivot a I H) (x : Key) :
    reflect (chi q) a I H x * (pack I (component w true)).a =
    dot I (pack I (component w true)) (ray (chi q) x) * (vector (chi q) a I H).a :=
  Tern.laplace I _ (ray (chi q) x) _ _ _
    (on_pair hq line sh slots f (x := a.p.a) (by simp [Two.keys]))
    (on_pair hq line sh slots f (x := a.p.b) (by simp [Two.keys]))
    (band_law hq line sh slots f good.1)

theorem actual_pivot (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    (good : Pivot a I H) : (vector (chi q) a I H).a ≠ 0 := by
  intro nil
  have e := on_rays hq line sh slots f good a.m.a
  rw [nil,mul_zero] at e
  have zero := (mul_eq_zero.mp e).resolve_right (first_nonzero line slots)
  apply good.2
  exact flat hq _ ((reflect_image (chi_add hq) a I H a.m.a).trans zero)

theorem signed_value (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper) (good : Pivot a I H) (x : Key) :
    reflect (chi q) a I H x * (pack I (component w true)).a =
    pairWave q w (true,x) * (vector (chi q) a I H).a := by
  have e := on_rays hq line sh slots f good x
  rw [at_dot hq f line slots] at e
  exact e

theorem vanish_roll {p : Roll} (all : ∀ k, p k = 0) :
    value (chi q) p = 0 := by
  have z : p = 0 := funext all
  rw [z,read_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
