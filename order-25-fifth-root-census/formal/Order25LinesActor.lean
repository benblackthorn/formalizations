module

public import Order25LinesConfig
import Mathlib.Tactic.Ring

/-! Describe the chart action of a relabelling and characterize reachability by that action. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

/-- A relabelling pairs a row permutation with an affine permutation of the five fibres. -/
abbrev Gamma := Equiv.Perm F × ({q : F // q ≠ 0} × F)

/-- Apply the affine part of the relabelling to the fibre index k. -/
@[expose]
def clock (g : Gamma) (k : F) : F := g.2.1.val*k + g.2.2

/-- Substitute the same row and fibre changes into both the permutations and the offsets. -/
@[expose]
def pull (g : Gamma) (B : Chart) : Chart where
  π := fun k => g.1.trans (B.π (clock g k))
  D := fun k s => B.D (clock g k) (g.1 s)

theorem same_pull (g : Gamma) {B C : Chart} (h : Same B C) :
    Same (pull g B) (pull g C) := by
  obtain ⟨⟨a,c,ha,hπ⟩,⟨f,t,b,d,hD⟩⟩ := h
  constructor
  · exact ⟨(fun k => a (clock g k)), (fun k => c (clock g k)),
      (fun k => ha (clock g k)),fun k s => hπ (clock g k) (g.1 s)⟩
  · refine ⟨(fun s => f (g.1 s) + g.2.2 * t (g.1 s)),
      (fun s => g.2.1.val * t (g.1 s)),
      (fun k => b (clock g k)),(fun k => d (clock g k)),?_⟩
    intro k s
    simp only [pull,Equiv.trans_apply,hD,clock]
    ring

/-- The action of a relabelling on charts modulo output alignment and phase changes. -/
@[expose] def act (g : Gamma) : Config → Config :=
  Quotient.lift (fun B => point (pull g B))
    (fun _ _ h => (point_eq _ _).mpr (same_pull g h))

theorem act_point (g : Gamma) (B : Chart) : act g (point B) = point (pull g B) := rfl

theorem reach_iff (B C : Chart) : Reach B C ↔ ∃ g, act g (point B) = point C := by
  constructor
  · rintro ⟨r,q,e,f,t,a,b,c,d,hq,ha,hπ,hD⟩
    refine ⟨(r,⟨q,hq⟩,e),?_⟩
    rw [act_point,point_eq]
    exact ⟨⟨a,c,ha,hπ⟩,⟨f,t,b,d,hD⟩⟩
  · rintro ⟨⟨r,q,e⟩,he⟩
    rw [act_point,point_eq] at he
    obtain ⟨⟨a,c,ha,hπ⟩,⟨f,t,b,d,hD⟩⟩ := he
    exact ⟨r,q.val,e,f,t,a,b,c,d,q.property,ha,hπ,hD⟩

end LegendrePairs.Order25.Lines.Orbit
