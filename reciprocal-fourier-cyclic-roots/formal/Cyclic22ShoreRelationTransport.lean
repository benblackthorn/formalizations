module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Equiv.Defs

/-! Finite coefficient relation transport under a semilinear equivalence. No Fourier, matroid,
or overlap-count definitions are used. -/

public section

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore

/-- The coefficient at a target label uses its original label and scale. -/
@[expose] def transportedCoeff {I J R S : Type*} [Semiring R] [Semiring S]
    (σ : R →+* S) (perm : I ≃ J) (scale : I → S) (c : I → R) (j : J) : S :=
  σ (c (perm.symm j)) * scale (perm.symm j)

/-- The relation equality and the individual nonzero coefficient tests are
preserved after transporting columns by the supplied semilinear equivalence. -/
theorem relation_iff_and_support {I J R S V W : Type*}
    [Fintype I] [Fintype J] [Semiring R] [Semiring S] [NoZeroDivisors S]
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module S W]
    {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : V ≃ₛₗ[σ] W) (perm : I ≃ J) (x : I → V) (y : J → W)
    (scale : I → S) (c : I → R)
    (hImage : ∀ i, e (x i) = scale i • y (perm i))
    (hScale : ∀ i, scale i ≠ 0) :
    (((∑ i : I, c i • x i) = 0) ↔
      ((∑ j : J, transportedCoeff σ perm scale c j • y j) = 0)) ∧
      (∀ i, transportedCoeff σ perm scale c (perm i) ≠ 0 ↔ c i ≠ 0) := by
  have hsum : e (∑ i : I, c i • x i) =
      ∑ j : J, transportedCoeff σ perm scale c j • y j := by
    calc
      _ = ∑ i : I, e (c i • x i) :=
        map_sum e.toLinearMap.toAddMonoidHom (fun i : I => c i • x i) Finset.univ
      _ = ∑ i : I, (σ (c i) * scale i) • y (perm i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smulₛₗ, hImage i, smul_smul]
      _ = ∑ i : I, transportedCoeff σ perm scale c (perm i) • y (perm i) := by
        simp only [transportedCoeff, Equiv.symm_apply_apply]
      _ = _ := perm.sum_comp (fun j : J => transportedCoeff σ perm scale c j • y j)
  have hσ : Function.Injective σ := by
    intro a b hab
    have h := congrArg (fun s : S => τ s) hab
    simpa only [RingHomInvPair.comp_apply_eq (σ := σ) (σ' := τ)] using h
  constructor
  · constructor
    · intro h
      rw [← hsum, h, map_zero]
    · intro h
      apply e.toEquiv.injective
      change e (∑ i : I, c i • x i) = e 0
      rw [hsum, h, map_zero]
  · intro i
    simp only [transportedCoeff, Equiv.symm_apply_apply]
    constructor
    · intro h hc
      exact h (by rw [hc, map_zero, zero_mul])
    · intro hc hp
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hp with hz | hs
      · exact hc (hσ (hz.trans (map_zero σ).symm))
      · exact hScale i hs

end Legendre.Kary.Signed.Cyclic22Shore
