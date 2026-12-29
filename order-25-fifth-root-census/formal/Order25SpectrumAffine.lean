module

public import Order25SpectrumInterpolate
import Order25FifthProfileLaw
import Mathlib.Algebra.Field.ZMod

public section

/- The common row input and affine key maps act on the actual ordinary panels.
   Strip signs are taken in the pullback-to-target direction. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter basic)
open LegendrePairs.Order25.FifthCensus.ProfileData
  (strip plain panel panel_table classify)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem physical_sheet (T : PhaseTable) :
    panel plain (axes T) = entries phase (letter basic T) := by
  rw [panel_table]; rfl

/-- The affine permutation with nonzero slope u and intercept x. -/
def stretch (u x : F) (nu : u ≠ 0) : Equiv.Perm F where
  toFun s := u*s+x
  invFun s := u⁻¹*(s-x)
  left_inv s := by dsimp only; rw [add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ nu,one_mul]
  right_inv s := by dsimp only; rw [← mul_assoc,mul_inv_cancel₀ nu,one_mul,sub_add_cancel]

theorem affine {T U : PhaseTable} (u v x y : F) (nu : u≠0) (nv : v≠0)
    (e : strip plain (fun s k => T (u*s+x,v*k+y)) (axes U)) :
    Compare (letter basic T) (letter basic U) := by
  change ordinary (entries phase (letter basic T)) (entries phase (letter basic U))
  rw [← physical_sheet,← physical_sheet,classify]
  refine ⟨(stretch u x nu,⟨v,nv⟩,y),?_,e⟩
  refine ⟨fun _ => u⁻¹,fun _ => -(u⁻¹*x),fun _ => inv_ne_zero nu,?_⟩
  intro k s
  change s=u⁻¹*(u*s+x)+ -(u⁻¹*x)
  rw [mul_add,← mul_assoc,inv_mul_cancel₀ nu,one_mul]
  ring

theorem unstrip {T : PhaseTable} (h : EmptySix T) :
    Compare (letter basic T) (letter basic (core T)) := by
  apply compare_reverse
  apply affine 1 1 0 0 one_ne_zero one_ne_zero
  simpa only [one_mul,add_zero,axes] using! residual h

/-- The exponent table with identity directions and phase s²k²(a + bs + ck). -/
@[expose]
def abc (a b c : F) := letter basic (sparse a b c)

theorem scaled (a b c u v x y : F) (nu : u≠0) (nv : v≠0) :
    Compare (abc a b c) (abc (u^2*v^2*(a+3*b*x+3*c*y)) (u^3*v^2*b) (u^2*v^3*c)) := by
  unfold abc
  apply affine u v x y nu nv
  refine ⟨fun s => -((u*s+x)^2*y^2*(a+b*(u*s+x)+c*y)),
          fun k => -(x^2*v^2*k^2*(a+b*x+3*c*y+c*v*k)),
          fun s => -((u*s+x)^2*v*(2*y*(a+b*(u*s+x))+3*c*y^2)),
          fun k => -(v^2*k^2*u*(2*x*(a+3*c*y+c*v*k)+3*b*x^2)),?_⟩
  intro s k
  simp only [axes,sparse,plain,Equiv.refl_apply]
  ring

theorem shift_first (a b c : F) (n : b ≠ 0 ∨ c ≠ 0) :
    Compare (abc 0 b c) (abc a b c) := by
  have exists_shift : ∃ x y : F, 3*b*x+3*c*y=a := by
    rcases n with hb|hc
    · refine ⟨a/(3*b),0,?_⟩
      rw [mul_zero,add_zero,mul_comm (3*b),div_mul_cancel₀ _ (mul_ne_zero (by decide) hb)]
    · refine ⟨0,a/(3*c),?_⟩
      rw [mul_zero,zero_add,mul_comm (3*c),div_mul_cancel₀ _ (mul_ne_zero (by decide) hc)]
  obtain ⟨x,y,e⟩ := exists_shift
  simpa only [one_pow,one_mul,zero_add,e] using
    scaled 0 b c 1 1 x y one_ne_zero one_ne_zero

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
