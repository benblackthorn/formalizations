module

public import Cyc22SquareTideReducedGuards

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Only four masks are data; there is no weight, rank, stabilizer,
or assumed accepted bit. -/
abbrev Word := @Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.WallTag
/-- A finite set of words, each encoding four key sets. -/
abbrev Book := Finset Word

/-- Decode the four masks of a word into two tiles. -/
@[expose] def printWord (w : Word) : Duel :=
  ((decode w.1,decode w.2.1),(decode w.2.2.1,decode w.2.2.2))

/-- Encode the two tiles as four bit masks. -/
@[expose] def encodeWord (T : Duel) : Word :=
  (digitCode T.1.1,digitCode T.1.2,digitCode T.2.1,digitCode T.2.2)

theorem word_rigid {P Q : Duel} (h : encodeWord P=encodeWord Q) : P=Q := by
  have a : digitCode P.1.1=digitCode Q.1.1 := congrArg Prod.fst h
  have b : digitCode P.1.2=digitCode Q.1.2 := congrArg (fun w : Word => w.2.1) h
  have c : digitCode P.2.1=digitCode Q.2.1 := congrArg (fun w : Word => w.2.2.1) h
  have d : digitCode P.2.2=digitCode Q.2.2 := congrArg (fun w : Word => w.2.2.2) h
  exact Prod.ext (Prod.ext (digit_unique a) (digit_unique b))
    (Prod.ext (digit_unique c) (digit_unique d))

/-- The word survives decoding and encoding, and the decoded pair passes the required tests. -/
@[expose] def checkedWord (r s : ℕ) (w : Word) : Prop :=
  encodeWord (printWord w)=w ∧ Affirm r s (printWord w)

instance (r s : ℕ) (w : Word) : Decidable (checkedWord r s w) := by
  unfold checkedWord
  infer_instance

/-- Every word in the set passes the encoding and pair tests for sizes r and s. -/
@[expose] def faithful (r s : ℕ) (A : Book) : Prop :=
  ∀ w∈A,checkedWord r s w

theorem join_faithful {r s : ℕ} {A B : Book}
    (a : faithful r s A) (b : faithful r s B) : faithful r s (A∪B) := by
  intro w h
  rcases Finset.mem_union.mp h with u|v
  · exact a w u
  · exact b w v

theorem book_inj {r s : ℕ} {A : Book} (a : faithful r s A) :
    Set.InjOn printWord A := by
  intro u h v k e
  exact (a _ h).1.symm.trans ((congrArg encodeWord e).trans (a _ k).1)

theorem decode_book {r s : ℕ} {A : Book} (a : faithful r s A)
    {T : Duel} (e : encodeWord T∈A) : T∈A.image printWord :=
  Finset.mem_image.mpr ⟨encodeWord T,e,word_rigid (a _ e).1⟩

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
