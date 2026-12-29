module

public import Order25FifthProfileStatement
import Order25FifthProfileLaw
import Mathlib.Algebra.Field.ZMod

/-! Characterize ordinary equivalence for a constant profile by affine substitutions and phase
strips. -/

public section

namespace LegendrePairs.Order25.FifthCensus.ProfileData

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Alignment of the plain profile fixes the form of the original two input maps. -/
theorem plainActorAffine {g : Actor} (h : aligned (pull g plain) plain) :
    ∃ u v x y : F, u ≠ 0 ∧ v ≠ 0 ∧
      (∀ s : F, g.1 s = u*s+x) ∧
      (∀ k : F, key g k = v*k+y) := by
  obtain ⟨a,c,ha,eq⟩ := h
  refine ⟨(a 0)⁻¹,g.2.1.val,-((a 0)⁻¹ * c 0),g.2.2,
    inv_ne_zero (ha 0),g.2.1.property,?_,?_⟩
  · intro s
    have e := eq 0 s
    change s = a 0 * g.1 s + c 0 at e
    calc
      g.1 s = (a 0)⁻¹ * (a 0 * g.1 s) := by
        rw [← mul_assoc,inv_mul_cancel₀ (ha 0),one_mul]
      _ = (a 0)⁻¹ * s + -((a 0)⁻¹ * c 0) := by
        have hs : a 0 * g.1 s = s - c 0 := eq_sub_of_add_eq e.symm
        rw [hs, mul_sub, sub_eq_add_neg]
  · intro k
    change g.2.1.val*k+g.2.2 = g.2.1.val*k+g.2.2
    rfl

private def plainAffinePerm (u x : F) (hu : u ≠ 0) : Equiv.Perm F where
  toFun s := u*s+x
  invFun s := u⁻¹*(s-x)
  left_inv s := by dsimp only; rw [add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ hu,one_mul]
  right_inv s := by dsimp only; rw [← mul_assoc,mul_inv_cancel₀ hu,one_mul,sub_add_cancel]

/-- The strip runs from the pulled source to the target, on the original axes. -/
theorem ordinary_plain_iff_affine_strip (D E : Offsets) :
    ordinary (panel plain D) (panel plain E) ↔
      ∃ u v x y : F, u ≠ 0 ∧ v ≠ 0 ∧
        strip plain (fun s k => D (u*s+x) (v*k+y)) E := by
  constructor
  · intro h
    obtain ⟨g,ag,e⟩ := (classify plain plain D E).mp h
    obtain ⟨u,v,x,y,hu,hv,hr,hk⟩ := plainActorAffine ag
    have E₁ : move g D = fun s k => D (u*s+x) (v*k+y) := by
      funext s k
      change D (g.1 s) (key g k) = _
      rw [hr,hk]
    exact ⟨u,v,x,y,hu,hv,E₁ ▸ e⟩
  · rintro ⟨u,v,x,y,hu,hv,e⟩
    let g : Actor := (plainAffinePerm u x hu,⟨v,hv⟩,y)
    apply (classify plain plain D E).mpr
    refine ⟨g,?_,?_⟩
    · refine ⟨fun _ => u⁻¹,fun _ => -(u⁻¹*x),fun _ => inv_ne_zero hu,?_⟩
      intro k s
      change s = u⁻¹*(u*s+x) + -(u⁻¹*x)
      rw [mul_add,← mul_assoc,inv_mul_cancel₀ hu,one_mul]
      ring
    · change strip plain (fun s k => D (u*s+x) (v*k+y)) E
      exact e

end LegendrePairs.Order25.FifthCensus.ProfileData
