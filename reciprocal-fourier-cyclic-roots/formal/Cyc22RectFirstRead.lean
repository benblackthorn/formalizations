module

public import Cyc22RectNumberGeometry
public import Cyc22GapThreeSquareGeometry

public section

open scoped BigOperators Classical

namespace Cyc22.Rect

open Cyc22.Shared93 Cyc22.Shared93.Dual Cyc22.Shared93.Orbit Cyc22.GapThree
open Cyc22.GapTwo.LocalRoute

theorem first_read (p : Cell) :
    aperture p.1.card p.2.card p.1 p.2 ↔ capacity p ∧ firstTest p := by
  constructor
  · rintro ⟨_,_,l,f,X,Y,M,N,lo,hi,ord,lord,tie,ltie,b1,b2,strict,repeatLess⟩
    have lowShape : shape p.1 Y.card (X ∩ Y).card := ⟨l,X,Y,lo,ord,tie,rfl,rfl⟩
    have highShape : shape p.2 N.card (M ∩ N).card := ⟨f,M,N,hi,lord,ltie,rfl,rfl⟩
    obtain ⟨r,u⟩ := shape_unique lowShape (read_shape _)
    obtain ⟨s,v⟩ := shape_unique highShape (read_shape _)
    have y : Y.card = low p.1 := r
    have z : N.card = low p.2 := s
    have eU : (X∩Y).card = shared p.1 := u
    have eV : (M∩N).card = shared p.2 := v
    have a := (lo.split (fun _ => 0)).1.symm.trans (figures p.1).1.symm
    have b := (hi.split (fun _ => 0)).1.symm.trans (figures p.2).1.symm
    rw [y] at a
    rw [z] at b
    have x := Nat.add_right_cancel a
    have m := Nat.add_right_cancel b
    exact ⟨⟨by simpa only [x,eV] using b1,by simpa only [m,eU] using b2⟩,
      by simpa only [m,x] using strict,by simpa only [eV,y] using repeatLess⟩
  · rintro ⟨⟨c,d⟩,strict,small⟩
    obtain ⟨l,X,Y,lo,ord,tie,x,y,u⟩ := original_bits p.1
    obtain ⟨f,M,N,hi,lord,ltie,m,n,v⟩ := original_bits p.2
    exact ⟨rfl,rfl,l,f,X,Y,M,N,lo,hi,ord,lord,tie,ltie,
      by simpa only [x,v] using c,by simpa only [m,u] using d,
      by simpa only [m,x] using strict,by simpa only [v,y] using small⟩

theorem fires_cases (p : Cell) : fires p ↔ firstTest p ∨ secondTest p := by
  unfold fires firstTest
  split <;> simp_all

namespace Grading.Regular

/-- All ordered label pairs of equal width, with the strictly larger
parity layer on the first shore. The repeated-key cap is strict. -/
noncomputable def selected : Finset Cell :=
  Finset.univ.filter fun p => p.1.card=p.2.card ∧ firstTest p

theorem selected_iff (p : Cell) :
    p ∈ selected ↔ p.1.card=p.2.card ∧ firstTest p := by
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and]

end Grading.Regular

end Cyc22.Rect
