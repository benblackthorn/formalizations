module

public import ConductorDescent.Further.AtFortyFour.Projection.Reading

/-!
# No projected lift

If there are only three levels in all, use the line argument.
Otherwise the isolated product has two nonzero factors.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}
variable {H : Higher 3 n G} {f : Chart k G} {p : Case}

private theorem permutes (p : Case) (k : Bool) (c : I) :
    origin p (plus k c (step k p)) = origin p c ∧
    gap p (plus k c (step k p)) = gap p c := by
  revert p k c
  decide +kernel

private theorem moving (fst : first H f = marks p) (lifted : Lifted k p (second H f)) (c : I) :
    ∑ e ∈ pool k (step k p) c, block H f e (tops p (second H f) c) ≠ 0 := by
  apply bundle_ne (at_origin fst c) (j := gap p c)
  · rw [at_gap fst lifted]
    exact Ne.symm (top_ne p _ _)
  rw [← (permutes p k c).2, at_gap fst lifted]
  exact Ne.symm (top_ne p _ _)

private theorem fixed (fst : first H f = marks p) (lifted : Lifted k p (second H f)) (c : I) :
    ∑ e ∈ pool k (step k p) c, block H f e (0 : Nine) ≠ 0 := by
  apply bundle_ne (at_gap fst lifted c) (j := origin p c)
  · rw [at_origin fst]
    exact top_ne p _ _
  rw [← (permutes p k c).1, at_origin fst]
  exact top_ne p _ _

private theorem distance (u v : Nine) (hu : active u) (hv : active v) (h : active (u-v)) :
    (Line u 0 v ∧ active (u-v) ∧ active (u-0)) ∨
    (Line u v 0 ∧ active (u-0) ∧ active (u-v)) ∨
    (Line v u 0 ∧ active (v-0) ∧ active (v-u)) := by
  revert u v
  decide +kernel

private theorem three (hm : 9 ∣ 3^(n+1)) (fst : first H f = marks p)
    (lifted : Lifted k p (second H f)) (small : Simple (tops p (second H f))) : False := by
  obtain ⟨y,hy,small⟩ := small
  let a := tops p (second H f)
  have hit (c : I) : label H 9 (f.point (c,origin p c)) = a c := at_origin fst c
  have cover (x : G) : label H 9 x = a 0 ∨ label H 9 x = 0 ∨ label H 9 x = a y := by
    obtain ⟨⟨c,j⟩,rfl⟩ := f.point.surjective x
    change (code H f c j : Nine) = _ ∨ (code H f c j : Nine) = _ ∨
      (code H f c j : Nine) = _
    rcases at_any fst lifted c j with z | z | z
    · exact Or.inr (Or.inl z)
    · rw [z]
      exact (small c).imp_right Or.inr
    rw [z]
    exact (small _).imp_right Or.inr
  rcases distance _ _ (tag_active p _ 0) (tag_active p _ y) hy with
    ⟨line,s,t⟩ | ⟨line,s,t⟩ | ⟨line,s,t⟩
  · exact off_line H hm _ _ _ line (of_active s) (of_active t) cover _ (hit 0)
  · exact off_line H hm _ _ _ line (of_active s) (of_active t)
      (fun x => (cover x).imp_right Or.symm) _ (hit 0)
  exact off_line H hm _ _ _ line (of_active s) (of_active t)
    (fun x => by have := cover x; tauto) _ (hit y)

theorem no_projection (hm : 9 ∣ 3^(n+1)) (use : Used k p) (fst : first H f = marks p)
    (lifted : Lifted k p (second H f)) : False := by
  rcases alternatives k p use (fun c => second H f (anchor p c)) with small | ⟨x,hx⟩
  · exact three hm fst lifted small
  rcases hx with ⟨act,h⟩ | ⟨y,_,act,h⟩
  · apply separate hm (of_active act) (at_any fst lifted) h (moving fst lifted x)
    rw [sub_self]
    exact fixed fst lifted x
  apply separate hm (of_active act) (at_any fst lifted) h (moving fst lifted x)
  rw [sub_sub_cancel]
  exact moving fst lifted y

end Lift

end ConductorDescent.FortyFour
