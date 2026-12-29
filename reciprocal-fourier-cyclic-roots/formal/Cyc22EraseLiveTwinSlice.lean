module

public import Cyc22EraseLiveTwinAxes

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (layer in_layer component)
open Split.Trace (stripe)
open Split.Dyad (chi)
open Tern (Three dot pack ray axis focus joint same_dot each_dot reverse_zero isolate lower at_dot)
open Deck (Suit Fields)

variable {q : ℂ} {X Y : Finset G} {a : Row} {I H : Suit} {h w : G → ℂ}
    {K : Type} [CommRing K]

/-- Decomposition into a triple and two distinct additional keys. -/
abbrev Slice (U : Finset Key) (T : Three) (x y : Key) : Prop :=
  U = insert x (insert y T.keys) ∧ x ∉ insert y T.keys ∧ y ∉ T.keys

/-- Focus at the negative input key for the negated triple. -/
@[expose] def spot (u : Key → K) (H : Suit) (T : Three) (x : Key) := focus u T.neg H (-x)

theorem slice (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (slots : Fields Y I H) (f : I.Proper) {T : Three} {x y : Key}
    (split : Slice (layer Xᶜ false) T x y) :
    let u := chi q
    let z := pack I (component w true)
    let v := stripe q w true false
    11 * joint I H z (axis u T.neg H) = v x*spot u H T x + v y*spot u H T y := by
  let u := chi q
  let l := axis u T.neg H
  let k := component w true
  let v := stripe q w true false
  have mem := Split.present (A := X) line.2.1 line.2.2.2
  have off (i : Key) (skip : i ∉ I.keys) : k i = 0 := by
    rw [← slots.1] at skip
    exact Split.on_bit mem true i skip
  have vanish : (∑ i ∈ T.keys, v i * dot H l (ray u (-i))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have zero : dot H l (ray u (-i)) = 0 := reverse_zero u T H hi
    rw [zero,mul_zero]
  change 11 * joint I H (pack I k) l = v x*spot u H T x + v y*spot u H T y
  calc
    _ = dot H l (fun i => 11*k i) := by
      rw [← isolate I H f k l off]
      simp only [dot]
      ring
    _ = dot H l (fun i => ∑ j ∈ layer Xᶜ false, v j * ray u (-j) i) :=
      same_dot H l (fun i hi => (lower hq line slots i hi).symm)
    _ = ∑ j ∈ layer Xᶜ false, v j * dot H l (ray u (-j)) :=
      each_dot H l (fun j => ray u (-j)) _ v
    _ = _ := by
      erw [split.1,Finset.sum_insert split.2.1,Finset.sum_insert split.2.2,vanish,add_zero]
      rfl

theorem at_mid (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    {x : Key} (sel : x ∈ a.m.keys) :
    stripe q w true false x = 2 * dot I (pack I (component w true)) (ray (chi q) x) := by
  rw [at_dot hq f line slots]
  apply Split.Trace.stripe_pair hq (Split.present (A := X) line.2.1 line.2.2.2) true false
  change Split.tag true x ∈ X
  erw [← in_layer,(regions sh).1]
  exact Finset.mem_union.mpr (Or.inr sel)

theorem on_pair (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    {x : Key} (sel : x ∈ a.p.keys) :
    dot I (pack I (component w true)) (ray (chi q) x) = 0 := by
  rw [at_dot hq f line slots]
  exact Split.empty_key hq (Split.present (A := X) line.2.1 line.2.2.2)
    true x (show x ∈ Split.paired X by rw [sh.plus]; exact sel)

theorem first_nonzero (line : Lines q X Y h w) (slots : Fields Y I H) :
    (pack I (component w true)).a ≠ 0 := by
  apply (line.2.1 _).mpr
  erw [← in_layer,slots.1]
  exact show I.a ∈ I.keys by simp [Suit.keys]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
