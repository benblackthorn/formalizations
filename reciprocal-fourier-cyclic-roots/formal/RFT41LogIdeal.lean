module

public import RFT41LogFrame
public import RFT41CyclicLocalizationReceiver
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

public section

/- The two direction lists generate the very same ideal in the polynomial ring with one inverse
slot per physical label. No radical or point-set extensionality. -/

open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {I L R A B : Type*} [Fintype I] [Fintype L] [CommRing R]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
variable (F : Frame R I L) (p : L)

omit [Fintype L] in
theorem map_form (φ : A →ₐ[R] B) (x : I → A) (l : L) :
    φ (form F x l) = form F (φ ∘ x) l := by
  simp only [form,map_sum,map_mul,φ.commutes,Function.comp_apply]

omit [Fintype I] in
theorem map_coeff (φ : A →ₐ[R] B) (u : Slots I L A) (i : I) :
    φ (coeff F u i) = coeff F (φ ∘ u) i := by
  simp only [coeff,Y,map_sum,map_mul,φ.commutes,Function.comp_apply]

/-- Polynomial ring on coordinates and labelled inverse variables. -/
abbrev Raw (R I L : Type*) [CommRing R] := MvPolynomial (I ⊕ L) R

/-- Formal variables of the logarithmic chart. -/
@[expose] def vars (R I L : Type*) [CommRing R] : Slots I L (Raw R I L) := MvPolynomial.X

theorem vanishes {J : Type*} (s : J → A) (j : J) :
    Ideal.Quotient.mk (equations s) (s j) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  unfold equations
  exact Ideal.subset_span ⟨j,rfl⟩

end
end CyclicLocalizationFragment.LogChart
