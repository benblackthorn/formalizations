module

public import Order25GapPairRigidScale

public section

/- Realize the scales on both labelled secondary axes. These are ordinary moves,
   not formal polynomial substitutions. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Strips (ray small)

/-- Scale the first site coordinate by a and divide the second by a factor chosen per fibre. -/
def adjust (a : F) (na : a ≠ 0) (d : F → F) (nd : ∀ u, d u ≠ 0) :
    Equiv.Perm Axis where
  toFun i := (a*i.1,(d i.1)⁻¹*i.2)
  invFun i := (a⁻¹*i.1,d (a⁻¹*i.1)*i.2)
  left_inv i := by
    change (a⁻¹*(a*i.1),d (a⁻¹*(a*i.1))*((d i.1)⁻¹*i.2))=i
    rw [← mul_assoc,inv_mul_cancel₀ na,one_mul,← mul_assoc,mul_inv_cancel₀ (nd _),one_mul]
  right_inv i := by
    change (a*(a⁻¹*i.1),(d (a⁻¹*i.1))⁻¹*(d (a⁻¹*i.1)*i.2))=i
    rw [← mul_assoc,mul_inv_cancel₀ na,one_mul,← mul_assoc,inv_mul_cancel₀ (nd _),one_mul]

theorem realize (z : Params) {α β : F} (na : α ≠ 0) (nb : β ≠ 0) :
    Compare (centered z) (centered (scale α β z)) := by
  refine compare_iff.mpr ⟨adjust α na (fun _ => β) (fun _ => nb),
    adjust β nb (factor α) (factor_live na),fun _ => 0,fun _ => 0,?_⟩
  rintro ⟨u,x⟩ ⟨v,y⟩
  change x*v + ray v u*y + small (scale α β z) u v =
    (β⁻¹*x*(β*v) + ray (β*v) (α*u)*((factor α v)⁻¹*y) +
      small z (α*u) (β*v)) + 0 + 0
  rw [scale_ray nb,scale_small]
  calc
    _ = (β⁻¹*β)*(x*v) + (factor α v*(factor α v)⁻¹)*(ray v u*y) +
        small (scale α β z) u v := by
          rw [inv_mul_cancel₀ nb,mul_inv_cancel₀ (factor_live na v),one_mul,one_mul]
    _ = _ := by ring

theorem compare_scale (z w : Params) :
    Compare (shifted z) (shifted w) ↔
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ w = scale α β z := by
  constructor
  · intro h
    exact necessity (compare_join (compare_reverse (centered_read z))
      (compare_join h (centered_read w)))
  · rintro ⟨α,β,na,nb,rfl⟩
    exact compare_join (centered_read z) (compare_join (realize z na nb)
      (compare_reverse (centered_read _)))

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
