module

public import Cyc22L198ReturnPoint
public import Cyc22EraseChartCut

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (Lines Live roster)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice coord varAt intoAfter radial)
open RF.CyclicRootRoles.At22.FixChart
  (Old old_surj old_zero oldImage residue stretch shrink left speed alpha beta
   map_radial map_time map_first)
open RF.CyclicRootRoles.At22.Overlap (ev rec_value)
noncomputable section
attribute [local irreducible] roster labels
variable {H : Weight} {i l : G} {m : Mark} {z : Pair}
variable {k : ↥(roster zeta)} {h w : Vec}
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support (primalAt)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags (leftAt original_chart)
open CompareAtlas (primitive)
variable (c : Choice zeta k h w)

theorem backward_primal {p : Old c →ₐ[ℂ] ℂ}
    (act : ∀ u : Ambient, p (oldImage c u) = ev z u) (unitX : alpha c = 1) :
    primalAt (c := c) p = z.1 := by
  funext j
  have t := backward_slot c act (.time j)
  rw [map_time,unitX,map_one,one_mul] at t
  have value : ev z (position j) = z.1 j := by
    rw [ev, position, MvPolynomial.eval_X]; rfl
  exact t.trans value

theorem backward_left {p : Old c →ₐ[ℂ] ℂ}
    (act : ∀ u : Ambient, p (oldImage c u) = ev z u) (unitC : beta c = 1) :
    leftAt (c := c) p = leftPart z.2 := by
  funext j
  have t := backward_slot c act (.first j)
  rw [map_first,unitC,map_one,one_mul] at t
  exact t.trans (rec_value z (.inl j))

theorem named {I V : Finset G} (rel : dependence z.2) (live : Live zeta I V)
    (line : Lines zeta I V (leftPart z.2) (R z.1)) :
    ∃ r ∈ labels, reads z r := by
  obtain ⟨x,y⟩ := literal_lines line
  rw [FR] at x
  rw [← determined rel] at y
  refine ⟨address (I,V), ?_, x, y⟩
  simp only [labels,Finset.mem_filter,Finset.mem_univ,true_and]
  exact of_live live

/- This direction uses neither a prescribed label for z nor a
   selected component. All of its original masks come from p. -/
theorem classify_unit (point : atBoundary (speed c) c.L (.inl c.I) z)
    (unitX : alpha c = 1) (unitC : beta c = 1) :
    ∃ r ∈ labels, reads z r := by
  obtain ⟨p,act⟩ := back_point c point
  have hr := backward_radial c act
  obtain ⟨live,line,_⟩ := original_chart (c := c) primitive p hr
  have x := backward_primal c act unitX
  have y := backward_left c act unitC
  rw [x] at live line
  rw [y] at line
  exact named (dependent point) live line

end
end RF.CyclicRootRoles.At22.Literal
