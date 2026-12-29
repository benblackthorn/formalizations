module

public import Cyc22SquareTenHoleScale
import Cyc22SquareTenFilters

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

/-- Simultaneous vanishing check of the first three moments weighted at one and b. -/
def firstThree (b : Z) (T : Finset Z) : Bool :=
  decide ((∑ x ∈ T, weightAt 1 b 1 x) = 0 ∧
          (∑ x ∈ T, weightAt 1 b 2 x) = 0 ∧
          (∑ x ∈ T, weightAt 1 b 3 x) = 0)

private theorem two_splits (P : Finset Z → Prop) {a b : Z} {S : Finset Z}
    (both : ∀ T ∈ S.powersetCard 2, P (insert a (insert b T)))
    (left : ∀ T ∈ S.powersetCard 3, P (insert a T))
    (right : ∀ T ∈ S.powersetCard 3, P (insert b T))
    (none : ∀ T ∈ S.powersetCard 4, P T) :
    ∀ T ∈ (insert a (insert b S)).powersetCard 4, P T :=
  step_card (a := a) (n := 3) P
    (step_card (a := b) (n := 2) (fun T => P (insert a T)) both left)
    (step_card (a := b) (n := 3) P right none)

private theorem reject2 :
    ∀ T ∈ (interior 2).powersetCard 4, firstThree 2 T ≠ true := by
  rw [show interior 2 = insert 3 (insert 4 {5,6,7,8,9,10}) by decide]
  apply two_splits (fun T => firstThree 2 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject3 :
    ∀ T ∈ (interior 3).powersetCard 4, firstThree 3 T ≠ true := by
  rw [show interior 3 = insert 2 (insert 4 {5,6,7,8,9,10}) by decide]
  apply two_splits (fun T => firstThree 3 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject4 :
    ∀ T ∈ (interior 4).powersetCard 4, firstThree 4 T ≠ true := by
  rw [show interior 4 = insert 2 (insert 3 {5,6,7,8,9,10}) by decide]
  apply two_splits (fun T => firstThree 4 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject5 :
    ∀ T ∈ (interior 5).powersetCard 4, firstThree 5 T ≠ true := by
  rw [show interior 5 = insert 2 (insert 3 {4,6,7,8,9,10}) by decide]
  apply two_splits (fun T => firstThree 5 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject6 :
    ∀ T ∈ (interior 6).powersetCard 4, firstThree 6 T ≠ true := by
  rw [show interior 6 = insert 2 (insert 3 {4,5,7,8,9,10}) by decide]
  apply two_splits (fun T => firstThree 6 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject7 :
    ∀ T ∈ (interior 7).powersetCard 4, firstThree 7 T ≠ true := by
  rw [show interior 7 = insert 2 (insert 3 {4,5,6,8,9,10}) by decide]
  apply two_splits (fun T => firstThree 7 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject8 :
    ∀ T ∈ (interior 8).powersetCard 4, firstThree 8 T ≠ true := by
  rw [show interior 8 = insert 2 (insert 3 {4,5,6,7,9,10}) by decide]
  apply two_splits (fun T => firstThree 8 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject9 :
    ∀ T ∈ (interior 9).powersetCard 4, firstThree 9 T ≠ true := by
  rw [show interior 9 = insert 2 (insert 3 {4,5,6,7,8,10}) by decide]
  apply two_splits (fun T => firstThree 9 T ≠ true) <;> apply check_leaf <;> decide +kernel

private theorem reject10 :
    ∀ T ∈ (interior 10).powersetCard 4, firstThree 10 T ≠ true := by
  rw [show interior 10 = insert 2 (insert 3 {4,5,6,7,8,9}) by decide]
  apply two_splits (fun T => firstThree 10 T ≠ true) <;> apply check_leaf <;> decide +kernel

theorem nowhere (b : Z) (nz : b ≠ 0) (ne : b ≠ 1) :
    ∀ T ∈ (interior b).powersetCard 4, firstThree b T ≠ true := by
  have rest : ∀ x : Z, x ≠ 0 → x ≠ 1 →
    x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 := by decide
  rcases rest b nz ne with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject2
  · exact reject3
  · exact reject4
  · exact reject5
  · exact reject6
  · exact reject7
  · exact reject8
  · exact reject9
  · exact reject10

theorem Overlap.reject {q : ℂ} {w : Frame.MapKey}
    {H Y M N : Finset Z} {d e : Z} (o : Overlap M N d e)
    (s : Sample q w H Y M N) (hq : IsPrimitiveRoot q 22)
    (h : H.card=4) (l : Y.card=3) (m : M.card=5) : False := by
  have test := s.holes hq o.cover o.origin.1 o.origin.2 (by omega) l
  obtain ⟨i,j,k⟩ := test.moments hq o.apart h l
  obtain ⟨nz,ne,p⟩ := o.inside m
  apply nowhere _ nz ne _ p
  unfold firstThree
  exact decide_eq_true ⟨o.scale 1 (by decide) (by decide) i,
    o.scale 2 (by decide) (by decide) j,o.scale 3 (by decide) (by decide) k⟩

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
