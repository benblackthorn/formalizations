module

public import Cyc22EraseLiveTwinSlice

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (layer component)
open Split.Dyad (chi)
open Tern (Three Four dot pack ray axis sample joint cof laplace)
open Deck (Suit Fields)

variable {q : ℂ} {X Y : Finset G} {a : Row} {I H : Suit} {h w : G → ℂ}
    {K : Type} [CommRing K]

/-- Two weighted character values corrected by a sampled cofactor. -/
@[expose] def band (u : Key → K) (H : Suit) (T : Three) (x y i : Key) :=
  2 * (ray u x i * spot u H T x + ray u y i * spot u H T y) -
  11 * sample H (axis u T.neg H) i

theorem band_dot (u : Key → K) (I H : Suit) (T : Three) (x y : Key) (z : Four K) :
    dot I z (band u H T x y) =
      2 * (dot I z (ray u x) * spot u H T x + dot I z (ray u y) * spot u H T y) -
      11 * joint I H z (axis u T.neg H) := by
  simp only [band,joint,dot]
  ring

/-- Decomposition of the combined keys using two positions from the middle triple. -/
abbrev Usable (a : Row) (T : Three) (x y : Key) : Prop :=
  Slice (a.r.keys ∪ a.m.keys) T x y ∧ x ∈ a.m.keys ∧ y ∈ a.m.keys

theorem band_law (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    {T : Three} {x y : Key} (sel : Usable a T x y) :
    dot I (pack I (component w true)) (band (chi q) H T x y) = 0 := by
  have g : Slice (layer Xᶜ false) T x y := by rw [(regions sh).2]; exact sel.1
  have e := slice hq line slots f g
  dsimp only at e
  rw [at_mid hq line sh slots f sel.2.1,at_mid hq line sh slots f sel.2.2] at e
  rw [band_dot,e]
  ring

/-- Triple consisting of the two absent keys and one extra key. -/
@[expose] def star (a : Row) (c : Key) : Three := ⟨a.r.a,a.r.b,c⟩

/-- Band comparison using the first two middle positions. -/
@[expose] def front (u : Key → K) (a : Row) (H : Suit) :=
  band u H (star a a.m.c) a.m.a a.m.b

/-- Band comparison using the last two middle positions. -/
@[expose] def back (u : Key → K) (a : Row) (H : Suit) :=
  band u H (star a a.m.a) a.m.b a.m.c

theorem both : ∀ t : Slot, let a := table t;
    Usable a (star a a.m.c) a.m.a a.m.b ∧
    Usable a (star a a.m.a) a.m.b a.m.c := by decide

/-- Cofactors of the paired character rows and the front comparison row. -/
@[expose] def vector (u : Key → K) (a : Row) (I H : Suit) :=
  cof I (ray u a.p.a) (ray u a.p.b) (front u a H)

/-- Pairing of the cofactor vector with the back comparison row. -/
@[expose] def residual (u : Key → K) (a : Row) (I H : Suit) := dot I (vector u a I H) (back u a H)

theorem scale_law (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    {t : Slot} (sh : Shape X (table t)) (slots : Fields Y I H) (f : I.Proper)
    (v : Key → ℂ) :
    let z := pack I (component w true)
    let vec := vector (chi q) (table t) I H
    dot I vec v * z.a = dot I z v * vec.a :=
  laplace I _ v _ _ _
    (on_pair hq line sh slots f (x := (table t).p.a) (by simp [Two.keys]))
    (on_pair hq line sh slots f (x := (table t).p.b) (by simp [Two.keys]))
    (band_law hq line sh slots f (both t).1)

theorem singular (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    {t : Slot} (sh : Shape X (table t)) (slots : Fields Y I H) (f : I.Proper) :
    residual (chi q) (table t) I H = 0 := by
  obtain ⟨h,w,line⟩ := live.2.2.2
  have test := scale_law hq line sh slots f (back (chi q) (table t) H)
  have b : dot I (pack I (component w true)) (back (chi q) (table t) H) = 0 :=
    band_law hq line sh slots f (both t).2
  dsimp only at test
  rw [b,zero_mul] at test
  exact (mul_eq_zero.mp test).resolve_right (first_nonzero line slots)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
