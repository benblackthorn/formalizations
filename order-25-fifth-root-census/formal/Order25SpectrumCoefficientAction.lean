module

public import Order25SpectrumInterpolate
import Order25PlainActorAffine
import Order25PlainStripMoments
import Mathlib.Algebra.Field.ZMod

/-! Characterize ordinary equivalence of sparse phases by the action on their coefficients. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open LegendrePairs.Order25.FifthCensus.ProfileData
  (plain strip panel ordinary_plain_iff_affine_strip)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem scaled_strip (a b c u v x y : F) :
    strip plain (fun s k => sparse a b c (u*s+x,v*k+y))
      (axes (sparse (u^2*v^2*(a+3*b*x+3*c*y)) (u^3*v^2*b) (u^2*v^3*c))) := by
  refine ⟨fun s => -((u*s+x)^2*y^2*(a+b*(u*s+x)+c*y)),
          fun k => -(x^2*v^2*k^2*(a+b*x+3*c*y+c*v*k)),
          fun s => -((u*s+x)^2*v*(2*y*(a+b*(u*s+x))+3*c*y^2)),
          fun k => -(v^2*k^2*u*(2*x*(a+3*c*y+c*v*k)+3*b*x^2)),?_⟩
  intro s k
  simp only [axes,sparse,plain,Equiv.refl_apply]
  ring

private theorem plain_strip_common {X Y Z : F → F → F}
    (hY : strip plain X Y) (hZ : strip plain X Z) :
    strip plain Y Z := by
  obtain ⟨f,g,j,h,eY⟩ := hY
  obtain ⟨f',g',j',h',eZ⟩ := hZ
  refine ⟨fun s => f' s-f s,fun k => g' k-g k,
    fun s => j' s-j s,fun k => h' k-h k,?_⟩
  intro s k
  rw [eZ s k,eY s k]
  ring

/-- Assemble the genuine iff once the separately checked gauge injection is bound. -/
theorem ordinary_sparse_iff_of_strip_injective
    (gauge : ∀ a b c A B C : F,
      strip plain (axes (sparse a b c)) (axes (sparse A B C)) →
        a = A ∧ b = B ∧ c = C)
    (a b c A B C : F) :
    ordinary (panel plain (axes (sparse a b c))) (panel plain (axes (sparse A B C))) ↔
      ∃ u v x y : F, u ≠ 0 ∧ v ≠ 0 ∧
        u^2*v^2*(a+3*b*x+3*c*y) = A ∧ u^3*v^2*b = B ∧ u^2*v^3*c = C := by
  constructor
  · intro e
    obtain ⟨u,v,x,y,hu,hv,h⟩ := (ordinary_plain_iff_affine_strip _ _).mp e
    have hh := plain_strip_common (scaled_strip a b c u v x y) h
    exact ⟨u,v,x,y,hu,hv,gauge _ _ _ _ _ _ hh⟩
  · rintro ⟨u,v,x,y,hu,hv,hA,hB,hC⟩
    apply (ordinary_plain_iff_affine_strip _ _).mpr
    refine ⟨u,v,x,y,hu,hv,?_⟩
    simpa only [hA,hB,hC] using! scaled_strip a b c u v x y

theorem ordinary_sparse_iff (a b c A B C : F) :
    ordinary (panel plain (axes (sparse a b c))) (panel plain (axes (sparse A B C))) ↔
      ∃ u v x y : F, u ≠ 0 ∧ v ≠ 0 ∧
        u^2*v^2*(a+3*b*x+3*c*y) = A ∧ u^3*v^2*b = B ∧ u^2*v^3*c = C :=
  ordinary_sparse_iff_of_strip_injective
    (fun a b c A B C => (strip_sparse_iff a b c A B C).mp) a b c A B C

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
