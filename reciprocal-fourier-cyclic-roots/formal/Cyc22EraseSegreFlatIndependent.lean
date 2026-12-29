module

public import Cyc22EraseSegreFlatPacket

public section

/- Lift a basis of the entire special algebra. No reducedness or
   generic degree is implicit in the choice of representatives. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

variable {s : R} {B : ι → R}

theorem bottom (basis : Frame s B) {f : ι → Param} (h : blend s B f = 0) (i : ι) :
    ev (0:ℂ) (f i) = 0 := by
  have at0 : specialize s s = algebraMap ℂ (Fibre s) 0 := by rw [parameter_zero,map_zero]
  have image := blend_at at0 B f
  rw [h,map_zero] at image
  have gone : (fun i => ev (0:ℂ) (f i)) = 0 :=
    basis.1 (image.symm.trans (map_zero _).symm)
  exact congrFun gone i

theorem divide_relation (reg : RegularAt s) (basis : Frame s B)
    {f : ι → Param} (h : blend s B f = 0) :
    ∃ g : ι → Param, blend s B g = 0 ∧ (∀ i, f i = Polynomial.X * g i) := by
  let g := fun i => Classical.choose (divide (f i) (bottom basis h i))
  have div (i : ι) : f i = Polynomial.X * g i :=
    Classical.choose_spec (divide (f i) (bottom basis h i))
  refine ⟨g,reg _ ?_,div⟩
  calc
    _ = blend s B (fun i => Polynomial.X * g i) := by rw [blend_mul,ev_X]
    _ = 0 := (congrArg (blend s B) (funext div).symm).trans h

theorem all_coefficients (reg : RegularAt s) (basis : Frame s B)
    (n : ℕ) (f : ι → Param) (h : blend s B f = 0) (i : ι) :
    (f i).coeff n = 0 := by
  induction n generalizing f with
  | zero => exact (constant_term _).trans (bottom basis h i)
  | succ n ih =>
    obtain ⟨g,hg,div⟩ := divide_relation reg basis h
    rw [div,Polynomial.coeff_X_mul]
    exact ih g hg

theorem independent (reg : RegularAt s) (basis : Frame s B)
    (f : ι → Param) (h : blend s B f = 0) (i : ι) : f i = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  change (f i).coeff n = 0
  exact all_coefficients reg basis n f h i

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
