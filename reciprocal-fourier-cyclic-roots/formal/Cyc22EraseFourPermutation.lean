module

public import Cyc22EraseFourIntersection

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Residue regarded as a key for comparisons. -/
@[expose] def ord (x : F) : Key := x

theorem tags12 (x y z : F) :
    (tags x y z).second = (tags y x z).second ∧
    (tags x y z).third = (tags y x z).third := by
  constructor <;> simp only [tags,Points.second,Points.third,Points.sum,Points.e2,Points.e3]
    <;> ring

theorem tags23 (x y z : F) :
    (tags x y z).second = (tags x z y).second ∧
    (tags x y z).third = (tags x z y).third := by
  constructor <;> simp only [tags,Points.second,Points.third,Points.sum,Points.e2,Points.e3]
    <;> ring

variable {x y a b d : F}

theorem swapH (h : Failure x y a b d) : Failure y x a b d := by
  obtain ⟨⟨nx,hx,ny,hy,xy,ha,hb,hd,ab,ad,bd⟩,s,t⟩ := h
  have sw {z : F} (e : Away x y z) : Away y x z := ⟨e.1,e.2.1,e.2.2.2,e.2.2.1⟩
  refine ⟨⟨ny,hy,nx,hx,xy.symm,sw ha,sw hb,sw hd,ab,ad,bd⟩,?_,?_⟩
  · rw [← s]; ring
  · obtain ⟨u,v⟩ := tags23 1 y x
    unfold Bad Collision
    rw [u,v]
    exact t

theorem swapA (h : Failure x y a b d) : Failure x y b a d := by
  obtain ⟨⟨nx,hx,ny,hy,xy,ha,hb,hd,ab,ad,bd⟩,s,t⟩ := h
  refine ⟨⟨nx,hx,ny,hy,xy,hb,ha,hd,ab.symm,bd,ad⟩,?_,?_⟩
  · rw [s]; ring
  · obtain ⟨u,v⟩ := tags12 b a d
    unfold Bad Collision
    rw [u,v]
    exact t

theorem swapB (h : Failure x y a b d) : Failure x y a d b := by
  obtain ⟨⟨nx,hx,ny,hy,xy,ha,hb,hd,ab,ad,bd⟩,s,t⟩ := h
  refine ⟨⟨nx,hx,ny,hy,xy,ha,hd,hb,ad,ab,bd.symm⟩,?_,?_⟩
  · rw [s]; ring
  · obtain ⟨u,v⟩ := tags23 a d b
    unfold Bad Collision
    rw [u,v]
    exact t

theorem sort_tail (h : Failure x y a b d) :
    ∃ u v w, ord u < ord v ∧ ord v < ord w ∧ Failure x y u v w := by
  have place {i j k : F} (e : Failure x y i j k) (ij : ord i < ord j) :
      ∃ u v w, ord u < ord v ∧ ord v < ord w ∧ Failure x y u v w := by
    obtain ⟨_,_,_,_,_,_,_,_,_,ik,jk⟩ := e.1
    rcases lt_or_gt_of_ne (show ord j ≠ ord k from jk) with f | f
    · exact ⟨i,j,k,ij,f,e⟩
    rcases lt_or_gt_of_ne (show ord i ≠ ord k from ik) with g | g
    · exact ⟨i,k,j,g,f,swapB e⟩
    · exact ⟨k,i,j,g,ij,swapA (swapB e)⟩
  obtain ⟨_,_,_,_,_,_,_,_,ab,_,_⟩ := h.1
  rcases lt_or_gt_of_ne (show ord a ≠ ord b from ab) with p | p
  · exact place h p
  · exact place (swapA h) p

theorem increasing_failure (h : Failure x y a b d) :
    ∃ u v i j k, ord u < ord v ∧ ord i < ord j ∧ ord j < ord k ∧ Failure u v i j k := by
  obtain ⟨u,v,w,m,n,e⟩ := sort_tail h
  obtain ⟨_,_,_,_,xy,_⟩ := h.1
  rcases lt_or_gt_of_ne (show ord x ≠ ord y from xy) with g | g
  · exact ⟨x,y,u,v,w,g,m,n,e⟩
  · exact ⟨y,x,u,v,w,g,m,n,swapH e⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
