module

public import Order25GapPairRigidAxes

public section

/- Read the actual coefficient action modulo the four removable strips. No a
   priori restriction on either input permutation. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Strips (ray small lift3 keep3 Stripped recovers lift_eq)

/-- The three coefficient weights under the two centered coordinate scalings. -/
@[expose]
def scale (α β : F) (z : Params) : Params :=
  (α^2*β^2*z.1,α^2*β^3*z.2.1,α^3*β^2*z.2.2)

/-- The row scale is cubed in the exceptional fibre and unchanged in each regular fibre. -/
def factor (α v : F) : F := if v=0 then α^3 else α

theorem factor_live {α : F} (n : α ≠ 0) (v : F) : factor α v ≠ 0 := by
  by_cases h : v=0
  · rw [factor,ite_eq_left h]; exact pow_ne_zero _ n
  · rw [factor,ite_eq_right h]; exact n

theorem scale_ray {β : F} (nb : β ≠ 0) (α u v : F) :
    ray (β*v) (α*u) = factor α v * ray v u := by
  by_cases h : v=0
  · subst v; simp [ray,factor,mul_pow]
  · simp only [ray,factor,ite_eq_right h,ite_eq_right (mul_ne_zero nb h)]

theorem scale_small (z : Params) (α β u v : F) :
    small z (α*u) (β*v) = small (scale α β z) u v := by
  simp only [small,scale]
  ring

theorem necessity {z w : Params} (h : Compare (centered z) (centered w)) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ w = scale α β z := by
  obtain ⟨R,S,f,g,e⟩ := compare_iff.mp h
  obtain ⟨α,β,na,nb,one,two⟩ := axes e
  refine ⟨α,β,na,nb,?_⟩
  have idRead : Stripped (small w) (lift3 w) := by
    refine ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,?_⟩
    intro u v
    rw [lift_eq]
    ring
  have movedRead : Stripped (small w) (lift3 (scale α β z)) := by
    refine ⟨fun u => f (u,0),fun v => g (v,0),fun u => β*(R (u,0)).2,
      fun v => (S (v,0)).2*factor α v,?_⟩
    intro u v
    have d := e (u,0) (v,0)
    simp only [centered,zero_mul,mul_zero,zero_add,one,two] at d
    rw [scale_ray nb,scale_small] at d
    rw [lift_eq,d]
    ring
  exact congrArg keep3 ((recovers idRead).symm.trans (recovers movedRead))

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
