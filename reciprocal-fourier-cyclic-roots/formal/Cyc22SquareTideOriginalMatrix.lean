module

public import Cyc22SquareTideOriginalRows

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

namespace Recovery
open Cyc22.Eleven
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Record the parity sign of a and its residue modulo eleven. -/
@[expose] def ticket (a : ℕ) : Cyc22.Eleven.Mark :=
  ⟨(-1 : ℤˣ)^a,⟨a%11,Nat.mod_lt _ (by decide)⟩⟩

/-- The signed exponent marks for all products of the ten row and ten column indices. -/
@[expose] def ticketMatrix (U V : Shore) : SignedTen :=
  Matrix.of fun i j => ticket ((pointAt U i).val * (pointAt V j).val)

theorem ticket_read {q : ℂ} (h : IsPrimitiveRoot q 22) (a : ℕ) :
    (((ticket a).sign : ℤ) : ℂ) * (-q)^(ticket a).power.val = q^a := by
  rw [entry_negative h a]
  simp [ticket]

theorem ordered_sample {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} (u : U.card=10) (v : V.card=10) :
    sample (ticketMatrix U V) (-q)=
      (block q U V).submatrix (indexTen U u) (indexTen V v) := by
  apply Matrix.ext
  intro i j
  change _ = q ^ ((indexTen U u i).val.val * (indexTen V v j).val.val)
  rw [indexTen_val U u i,indexTen_val V v j]
  exact ticket_read hq ((pointAt U i).val*(pointAt V j).val)

theorem physical_sample {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} (u : U.card=10) (v : V.card=10) :
    (sample (ticketMatrix U V) (-q)).rank=(block q U V).rank := by
  rw [ordered_sample hq u v]
  exact Matrix.rank_submatrix _ _ _

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
