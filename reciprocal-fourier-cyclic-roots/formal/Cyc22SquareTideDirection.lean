module

public import Cyc22SquareTideDomain

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- For 5+5 keep the physical bit zero as first. Swapping the
layer names changes no address; it does not supply a second label. -/
theorem tie_redirect {U : Shore} {X Y : Finset Key}
    (h : presents U true X Y) : presents U false Y X := by
  intro d t
  cases d
  · exact h true t
  · exact h false t

/-- Layer sizes totaling ten with the smaller layer and tie orientation specified. -/
@[expose] def Slice (b : Bool) (X Y : Finset Key) (r : ℕ) : Prop :=
  X.card+r=10 ∧ Y.card=r ∧ r≤5 ∧ (r=5 → b=false)

theorem ordered_layer {U : Shore} {r : ℕ} (h : U.card=10) (u : low U=r) :
    ∃ b X Y, presents U b X Y ∧ Slice b X Y r ∧ (X∩Y).card=shared U := by
  obtain ⟨b,X,Y,p,o,_,x,y,k⟩ := original_bits U
  have yc : Y.card=r := by
    exact y.trans u
  have sum : X.card+r=10 := by
    have e := congrArg Finset.card (read_bed p)
    rw [bed_size,yc,h] at e
    exact e
  have lesser : r≤X.card := by rw [←yc]; exact o
  have twice : r+r≤10 := by
    rw [←sum]
    exact Nat.add_le_add_right lesser r
  have bound : r≤5 := by
    apply le_of_not_gt
    intro too
    exact (not_le_of_gt (show 10<r+r from Nat.add_lt_add too too)) twice
  cases b
  · exact ⟨false,X,Y,p,⟨sum,yc,bound,fun _ => rfl⟩,k⟩
  · by_cases w : r=5
    · have xs : X.card=5 := Nat.add_right_cancel
        (show X.card+5=5+5 by simpa only [w] using sum)
      exact ⟨false,Y,X,tie_redirect p,
        ⟨by rw [w,yc.trans w],xs.trans w.symm,bound,fun _ => rfl⟩,
        by rw [Finset.inter_comm,k]⟩
    · exact ⟨true,X,Y,p,⟨sum,yc,bound,fun t => (w t).elim⟩,k⟩

theorem slice_view {b : Bool} {X Y : Finset Key} {r : ℕ} (h : Slice b X Y r) :
    (bed b X Y).card=10 ∧ low (bed b X Y)=r ∧
      shared (bed b X Y)=(X∩Y).card := by
  obtain ⟨x,y,v,_⟩ := h
  have a : (bed b X Y).card=10 := by rw [bed_size,y,x]
  have s := (figures (bed b X Y)).1
  have d : Y.card≤X.card := by
    rw [y]
    apply Nat.le_of_add_le_add_right (b := r)
    rw [x]
    exact Nat.add_le_add v v
  have u : high (bed b X Y)=X.card := (bed_view _ _ _).1.trans (max_eq_left d)
  have count : low (bed b X Y)+X.card=10 := by
    simpa only [u,a,Nat.add_comm] using s
  have read : low (bed b X Y)=r := Nat.add_right_cancel (show
      low (bed b X Y)+X.card=r+X.card by
    rw [count,Nat.add_comm r X.card,x])
  exact ⟨a,read,(bed_view _ _ _).2⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
