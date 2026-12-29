module

public import Cyc22SquareTideDirection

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

theorem actual_read {q : ℂ} {r s : ℕ} {l f : Bool}
    {X Y M N : Finset Key} (a : Slice l X Y r) (b : Slice f M N s)
    (ord : r<s) :
    (bed l X Y,bed f M N)∈slab q r s ↔
      (M∩N).card<r ∧ (block q (bed l X Y) (bed f M N)).rank<10 := by
  obtain ⟨u,x,_⟩ := slice_view a
  obtain ⟨v,y,t⟩ := slice_view b
  have large {i n : ℕ} (width : n+i=10) (bound : i≤5) : i≤n := by
    apply Nat.le_of_add_le_add_right (b := i)
    rw [width]
    exact Nat.add_le_add bound bound
  have hX : high (bed l X Y)=X.card := by
    rw [(bed_view _ _ _).1,a.2.1,max_eq_left (large a.1 a.2.2.1)]
  have hM : high (bed f M N)=M.card := by
    rw [(bed_view _ _ _).1,b.2.1,max_eq_left (large b.1 b.2.2.1)]
  have h : high (bed f M N)<high (bed l X Y) := by
    rw [hM,hX]
    apply Nat.lt_of_add_lt_add_right (n := r)
    calc
      M.card+r < M.card+s := Nat.add_lt_add_left ord M.card
      _ = X.card+r := b.1.trans a.1.symm
  rw [in_slab,positive_ten]
  constructor
  · rintro ⟨⟨_,_,_,k,z⟩,_,_⟩
    exact ⟨by simpa only [t,x] using k,z⟩
  · rintro ⟨k,z⟩
    exact ⟨⟨u,v,h,by simpa only [t,x] using k,z⟩,x,y⟩

theorem actual_preimage {q : ℂ} {p : Cell} {r s : ℕ}
    (h : p∈slab q r s) :
    ∃ l f X Y M N, Slice l X Y r ∧ Slice f M N s ∧ (M∩N).card<r ∧
      (bed l X Y,bed f M N)=p := by
  obtain ⟨m,u,v⟩ := (in_slab _ _ _ _).mp h
  obtain ⟨a,b,_,d,_⟩ := (positive_ten q p).mp m
  obtain ⟨l,X,Y,lo,x,_⟩ := ordered_layer a u
  obtain ⟨f,M,N,hi,y,c⟩ := ordered_layer b v
  exact ⟨l,f,X,Y,M,N,x,y,by simpa only [←c,u] using d,
    Prod.ext (read_bed lo) (read_bed hi)⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
