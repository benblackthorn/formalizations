module

public import BHP8TurnCompact
public import Mathlib.Topology.Constructions

import Mathlib.Topology.Separation.Hausdorff

public section

/- Pointwise topology. The preimage of a closed subgroup under a
   transported rotation circle is closed, including its unit equation. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Turn

/-- Closed collection of point transformations stable under products and two-sided inverses. -/
structure ClosedAction (S : Set (Point → Point)) : Prop where
  /-- The identity transformation belongs to the collection. -/
  one : id ∈ S
  /-- The collection is stable under composition. -/
  mul : ∀ {g h}, g ∈ S → h ∈ S → g ∘ h ∈ S
  /-- Every two-sided inverse of a member also belongs to the collection. -/
  inv : ∀ g h, g ∈ S → h ∘ g = id → g ∘ h = id → h ∈ S
  /-- Limits of the transformations remain in the collection. -/
  closed : IsClosed S

variable {c t : ℝ} (s : Frame c t)

/-- Transport a plane action with the indicated cosine and sine through the frame. -/
@[expose] def along (x : P) := s.push (E x.1 x.2)
/-- Unit-circle parameters whose transported actions lie in the closed collection. -/
def test (S : Set (Point → Point)) : Set P := {x | On x ∧ along s x ∈ S}

theorem along_one : along s (1,0) = id := by
  have eq : E 1 0 = id := by funext x; simp [E]
  change s.push (E 1 0) = id
  rw [eq]
  funext x
  simp [Frame.push]

theorem along_times (x y : P) : along s (times x y) = along s x ∘ along s y := by
  unfold along
  rw [← s.push_comp]
  apply congrArg s.push
  funext z
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [times,E,Function.comp_apply] <;> ring

theorem along_inverse {x : P} (h : On x) :
    along s (back x) ∘ along s x = id ∧ along s x ∘ along s (back x) = id := by
  unfold along
  rw [← s.push_comp,← s.push_comp]
  have p : E x.1 (-x.2) ∘ E x.1 x.2 = E 1 0 := by
    funext y
    rw [Function.comp_apply,undoE h]
    simp [E]
  have q : E x.1 x.2 ∘ E x.1 (-x.2) = E 1 0 := by
    funext y
    rw [Function.comp_apply,restoreE h]
    simp [E]
  change s.push (E x.1 (-x.2) ∘ E x.1 x.2) = id ∧
    s.push (E x.1 x.2 ∘ E x.1 (-x.2)) = id
  rw [p,q]
  exact ⟨along_one s,along_one s⟩

variable {S : Set (Point → Point)}

theorem test_system (g : ClosedAction S) : System (test s S) := by
  constructor
  · exact ⟨by norm_num [On],by rw [along_one]; exact g.one⟩
  · exact fun _ h => h.1
  · intro x hx y hy
    exact ⟨plus hx.1 hy.1,by rw [along_times]; exact g.mul hx.2 hy.2⟩
  · intro x hx
    have h : On x := hx.1
    have b : On (back x) := by simpa only [On,back,neg_sq] using h
    exact ⟨b,g.inv _ _ hx.2 (along_inverse s h).1 (along_inverse s h).2⟩

theorem continuous_along (hc : Continuous s.xyz) : Continuous (along s) := by
  apply continuous_pi
  intro x
  have k : Continuous (fun z : P => E z.1 z.2 (s.xyz.symm x)) := by
    unfold E
    exact continuous_const.prodMk
      (((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)).prodMk
        ((continuous_snd.mul continuous_const).add (continuous_fst.mul continuous_const)))
  exact hc.comp k

theorem test_closed (hc : Continuous s.xyz) (g : ClosedAction S) : IsClosed (test s S) := by
  have p : Continuous (fun x : P => x.1^2+x.2^2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have a : IsClosed {x : P | On x} := isClosed_eq p
    (show Continuous (fun _ : P => (1:ℝ)) from continuous_const)
  exact a.inter (g.closed.preimage (continuous_along s hc))

theorem saturate (hc : Continuous s.xyz) (g : ClosedAction S)
    {x : P} (u : On x) (mem : along s x ∈ S)
    (infinite : ∀ n : ℕ, value x ^ (n+1) ≠ 1) : Whole s S := by
  have hx : x ∈ test s S := ⟨u,mem⟩
  intro a b hab
  have hp : On (a,b) := hab
  exact (all (test_system s g) (test_closed s hc g) hx infinite hp).2

end Butson.EightMoment.Rotation.Circles.Turn
