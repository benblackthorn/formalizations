module

public import Cyc22SquareTideLetterCheck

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

/-- First-image nonvanishing is a cheap negative only. False first
bit here means arithmetic false, not an extra layer permutation. -/
@[expose] def initial (T : Duel) : Bool :=
  leftCell (ticketMatrix (bare T.1) (bare T.2)) 0

/-- Run the preliminary test and the ten by ten test on the shores of T. -/
@[expose] def catchTen (T : Duel) : Bool :=
  initial T && testTen (bare T.1) (bare T.2)

theorem catch_positive {T : Duel} (t : testTen (bare T.1) (bare T.2)=true) :
    catchTen T=true := by
  have e := t
  unfold testTen darkness at e
  have h := (Bool.and_eq_true_iff.mp e).1
  have v : ∀ j,leftCell (ticketMatrix (bare T.1) (bare T.2)) j=true :=
    of_decide_eq_true h
  exact Bool.and_eq_true_iff.mpr ⟨v 0,t⟩

/-- Both tiles have the required sizes and centers, lead their orbits and pass the pair test. -/
@[expose] def Affirm (r s : ℕ) (T : Duel) : Prop :=
  Ready r T.1 ∧ Ready s T.2 ∧ Lead T.1 ∧ Lead T.2 ∧ fittedTest r T

instance (r s : ℕ) (T : Duel) : Decidable (Affirm r s T) := by
  unfold Affirm
  infer_instance

theorem measured_read {r s : ℕ} {T : Duel} :
    T∈measured r s ↔ Affirm r s T := by
  rw [measured,Finset.mem_filter,centered_read]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2.1,h.2.2,h.1.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1,h.2.2.2.2⟩,h.2.2.1,h.2.2.2.1⟩⟩

/-- The set A includes every pair with leading masks Y and N that meets the stated tests. -/
@[expose] def OpenAt (r s : ℕ) (Y N : Finset Key) (A : Finset Duel) : Prop :=
  ∀ D∈bunch (s+1),acceptedHigh r s (N,D)=true → Lead (N,D) →
    ∀ Z∈bunch (r+1),Lead (Y,Z) →
      catchTen ((Y,Z),(N,D))=true → ((Y,Z),(N,D))∈A

theorem measured_exact {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (lo : 2≤r) (ord : r<s) (hi : s≤5) {A : Finset Duel}
    (upper : ∀ Y∈letters r,∀ N∈letters s,OpenAt r s Y N A)
    (lower : ∀ T∈A,Affirm r s T) : measured r s=A := by
  ext T
  constructor
  · intro e
    obtain ⟨a,b,t,u,k⟩ := measured_read.mp e
    have y := ticket_letter lo (le_trans ord.le hi) a t
    have n := ticket_letter (le_trans lo ord.le) hi b u
    have h := high_required hq ord hi (centered_read.mpr ⟨a,b,k⟩ : T∈centered r s)
    exact upper _ y _ n _ (in_bunch b.2.1) h u _ (in_bunch a.2.1)
      t (catch_positive k.2)
  · intro e
    exact measured_read.mpr (lower T e)

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
