module

public import Cyc22PrimePascal
public import Cyc22DigitsLabelCentralMoment
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.C22PrimeNewton
  (atValue integralTable pascal table_one table_image lift_rows)
open C22Digits (leading)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- One-way lift on a literal square, including size eleven.
No converse from the singular reduction and no use of the
proper-width digit criterion at its excluded endpoint. -/
theorem leading_full_square (q : C22ProjectiveRoot) {U V : Shore}
    (S : Split (p := 11) U) (hc : U.card = V.card)
    (hi : LinearIndependent (ZMod 11) (leading V S).row) :
    (c22OrderedFourierMinor q U V).rank = U.card := by
  let w := c22ActualCRTPrimeRoot q
  let v (j : ↥V) := j.val.val % 11
  let l (j : ↥V) := j.val.val % 2
  have hw : IsPrimitiveRoot w 11 := c22ActualCRTPrimeRoot_isPrimitiveRoot q
  have he : Function.Injective (fun i : Fin S.a => w ^ S.x i.val) := by
    unfold Split.x
    refine residue_injective (p := 11) (t := 5) (U := U) hw rfl
      (fun i : Fin S.a => S.e (Sum.inl i)) ?_ ?_
    · exact fun _ _ h => Sum.inl.inj (S.e.injective h)
    · intro i j
      rw [S.even,S.even]
  have ho : Function.Injective (fun i : Fin S.b => w ^ S.y i.val) := by
    unfold Split.y
    refine residue_injective (p := 11) (t := 5) (U := U) hw rfl
      (fun i : Fin S.b => S.e (Sum.inr i)) ?_ ?_
    · exact fun _ _ h => Sum.inr.inj (S.e.injective h)
    · intro i j
      rw [S.odd,S.odd]
  have hs : Fintype.card (Fin S.a ⊕ Fin S.b) = U.card := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,S.card]
  have hv : Fintype.card (Fin S.a ⊕ Fin S.b) = Fintype.card ↥V :=
    hs.trans (hc.trans (Fintype.card_coe V).symm)
  have hp : LinearIndependent (ZMod 11) (pascal S.a S.b v l).row := hi
  rw [← table_one S.a S.b S.x S.y] at hp
  have ht := lift_rows hw (integralTable S.a S.b S.x S.y v l) hv hp
  rw [table_image,hs] at ht
  have hr : (raw S.a S.b (fun i => w ^ S.x i) (fun i => w ^ S.y i)
      v (fun j => (-1)^l j)).rank = U.card := by
    rw [block_rank _ _ _ _ _ _ he ho]
    exact ht
  unfold v l at hr
  rw [S.raw_eq hw.pow_eq_one,Matrix.rank_submatrix,split_to_original q] at hr
  exact hr

/-- A true original deficiency therefore gives a nontrivial
coefficient pair in the leading signed matrix. -/
theorem leading_relation {q : C22ProjectiveRoot} {U V : Shore}
    (S : Split (p := 11) U) (hu : U.card = 11) (hv : V.card = 11)
    (hr : (c22OrderedFourierMinor q U V).rank < U.card) :
    ∃ c : Fin S.a ⊕ Fin S.b → ZMod 11,
      (∑ i, c i • (leading V S).row i) = 0 ∧
      ¬ (C22Digits.Tie.evenPoly S c = 0 ∧ C22Digits.Tie.oddPoly S c = 0) := by
  by_contra hn
  have hi : LinearIndependent (ZMod 11) (leading V S).row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have hz : C22Digits.Tie.evenPoly S c = 0 ∧ C22Digits.Tie.oddPoly S c = 0 := by
      by_contra hg
      exact hn ⟨c,h,hg⟩
    have hs := (S.card.trans hu).le
    cases i with
    | inl j =>
      exact C22Digits.Tie.recover (Nat.le_of_add_right_le hs)
        (c := fun k => c (Sum.inl k)) hz.1 j
    | inr j =>
      exact C22Digits.Tie.recover (Nat.le_of_add_left_le hs)
        (c := fun k => c (Sum.inr k)) hz.2 j
  exact (ne_of_lt hr) (leading_full_square q S (hu.trans hv.symm) hi)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
