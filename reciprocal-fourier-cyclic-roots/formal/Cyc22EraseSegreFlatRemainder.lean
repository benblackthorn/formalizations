module

public import Cyc22EraseSegreFlatIndependent

public section

/- Lift a basis of the entire special algebra. No reducedness or
   generic degree is implicit in the choice of representatives. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

/-- Representability as a polynomial combination of the given family. -/
@[expose] def Made (s : R) (B : ι → R) (x : R) := ∃ f : ι → Param, x = blend s B f

variable {s x y : R} {B : ι → R} {K : Finset R} {P : Param}

theorem Made.zero (s : R) (B : ι → R) : Made s B 0 := by
  exact ⟨fun _ => 0,by simp [blend]⟩

theorem Made.add (hx : Made s B x) (hy : Made s B y) : Made s B (x+y) := by
  obtain ⟨f,rfl⟩ := hx
  obtain ⟨g,rfl⟩ := hy
  exact ⟨fun i => f i + g i,(blend_add _ _ _ _).symm⟩

theorem Made.scale (P : Param) (hx : Made s B x) : Made s B (ev s P * x) := by
  obtain ⟨f,rfl⟩ := hx
  exact ⟨fun i => P * f i,(blend_mul _ _ _ _).symm⟩

theorem Made.free (hx : Made s B x) : Made s B (s*x) := by
  simpa only [ev_X] using Made.scale Polynomial.X hx

/-- Polynomial combination plus a remainder divisible by the parameter in the chosen span. -/
@[expose] def Pending (s : R) (B : ι → R) (K : Finset R) (x : R) :=
  ∃ u v, Made s B u ∧ SpanP s K v ∧ x = u + s*v

theorem remainder (basis : Frame s B) (x : R) :
    ∃ u v, Made s B u ∧ x = u + s*v := by
  obtain ⟨f,hf⟩ := basis.2 (specialize s x)
  let u := blend s B (con f)
  have at0 : specialize s s = algebraMap ℂ (Fibre s) 0 := by rw [parameter_zero,map_zero]
  have zero : specialize s (x-u) = 0 := by
    rw [map_sub]
    have hu := blend_at at0 B (con f)
    have ff : (fun i => ev (0:ℂ) (con f i)) = f := by
      funext i
      exact (ev (0:ℂ)).commutes (f i)
    rw [ff,hf] at hu
    exact sub_eq_zero.mpr hu.symm
  obtain ⟨v,hv⟩ := multiple_of_zero _ _ zero
  exact ⟨u,v,⟨con f,rfl⟩,by rw [← hv]; ring⟩

theorem one_mod (P : Param) (p0 : ev (0:ℂ) P = 1) :
    ∃ A : Param, P = factor A := by
  obtain ⟨A,h⟩ := divide (1-P) (by rw [map_sub,map_one,p0,sub_self])
  exact ⟨A,by rw [factor,← h]; ring⟩

theorem pending (basis : Frame s B) (p0 : ev (0:ℂ) P = 1)
    (cover : ∀ x, ∃ j : ℕ, SpanP s K (ev s P ^ j * x))
    (hx : SpanP s K x) : Pending s B K x := by
  obtain ⟨u,v,hu,e⟩ := remainder basis x
  obtain ⟨j,hj⟩ := cover v
  obtain ⟨A,hA⟩ := one_mod (P^j) (by rw [map_pow,p0,one_pow])
  rw [← map_pow,hA] at hj
  refine ⟨ev s (factor A) * u, ev s (factor A) * v + ev s A * x,
    Made.scale _ hu,.add hj (.scale A hx),?_⟩
  rw [e,factor_eval]
  ring

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
