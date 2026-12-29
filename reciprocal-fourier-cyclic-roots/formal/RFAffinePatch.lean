module

public import RFCompactProjective

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}

/-- Normalize on an actual original label. Its nonvanishing is already
part of the complement, so this is a single global affine decone. -/
structure Patch (L : I → Dual ℂ E) where
  /-- Label whose form is set equal to one in this patch. -/
  j : I
  /-- Chosen origin of the affine patch. -/
  o : E
  unit : L j o = 1

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem patch_exists [Nonempty I] (h : ∀ i, L i ≠ 0) : Nonempty (Patch L) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have hx : ∃ x, L j x ≠ 0 := by
    by_contra hn
    apply h j
    apply LinearMap.ext
    exact fun x => Classical.byContradiction fun ne => hn ⟨x, ne⟩
  obtain ⟨x, hx⟩ := hx
  exact ⟨⟨j, (L j x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩⟩

namespace Patch

variable (P : Patch L)

/-- Kernel of the form used for normalization. -/
noncomputable abbrev T := LinearMap.ker (L P.j)

/-- Basis indices of the patch kernel. -/
abbrev K := Fin (finrank ℂ P.T)

/-- Combined indices of kernel coordinates and inverse variables. -/
abbrev J := P.K ⊕ I

/-- Chosen basis of the kernel of the normalizing form. -/
noncomputable abbrev b := finBasis ℂ P.T

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem tangent (t : P.T) : L P.j t = 0 := t.property

/-- Projection onto the kernel parallel to the chosen origin. -/
noncomputable abbrev proj : E →ₗ[ℂ] P.T :=
  (LinearMap.id - (L P.j).smulRight P.o).codRestrict P.T (by
    intro y
    change L P.j (y - L P.j y • P.o) = 0
    rw [map_sub, map_smul, P.unit, smul_eq_mul, mul_one, sub_self])

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem proj_apply (y : E) : (P.proj y : E) = y - L P.j y • P.o := rfl

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem proj_origin : P.proj P.o = 0 := by
  apply Subtype.ext
  change (P.proj P.o : E) = 0
  rw [proj_apply, P.unit, one_smul, sub_self]

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem proj_tangent (t : P.T) : P.proj t = t := by
  apply Subtype.ext
  rw [proj_apply, P.tangent, zero_smul, sub_zero]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
