module

public import RFT41OrdinaryConstant

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- Real part of a complex form viewed as a real linear map. -/
noncomputable abbrev realCut (l : Dual ℂ E) : E →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (l.restrictScalars ℝ)

/-- Imaginary part of a complex form viewed as a real linear map. -/
noncomputable abbrev imagCut (l : Dual ℂ E) : E →ₗ[ℝ] ℝ :=
  Complex.imLm.comp (l.restrictScalars ℝ)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem flat_convex (J : Finset I) : Convex ℝ (flat L j J) := by
  intro x hx y hy a b _ _ hab
  constructor
  · rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hx.1, hy.1,
      ← add_smul, hab, one_smul]
  · intro i hi
    rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      hx.2 i hi, hy.2 i hi, smul_zero, smul_zero, add_zero]

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem through {J : Finset I} {x y : E} (hx : x ∈ flat L j J) (hy : y ∈ flat L j J)
    (c : ℂ) : flexible (flat L j J) (c • (x - y)) := by
  intro z hz
  apply Filter.Eventually.of_forall
  intro t
  constructor
  · rw [map_add, LinearMap.map_smul_of_tower, map_smul, map_sub, hx.1, hy.1,
      sub_self, smul_zero, smul_zero, add_zero, hz.1]
  · intro i hi
    rw [map_add, LinearMap.map_smul_of_tower, map_smul, map_sub, hx.2 i hi, hy.2 i hi,
      sub_self, smul_zero, smul_zero, add_zero, hz.2 i hi]

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem insert_flat (J : Finset I) (s : Set E) (i : I) :
    flat L j J ∩ s ∩ mid (realCut (L i)) ∩ mid (imagCut (L i)) =
      flat L j (insert i J) ∩ s := by
  ext x
  constructor
  · rintro ⟨⟨⟨⟨hx, hJ⟩, hs⟩, hr⟩, hi⟩
    refine ⟨⟨hx, ?_⟩, hs⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Complex.ext hr hi
    · exact hJ k hk
  · rintro ⟨⟨hx, hJ⟩, hs⟩
    have he := hJ i (Finset.mem_insert_self i J)
    refine ⟨⟨⟨⟨hx, fun k hk => hJ k (Finset.mem_insert_of_mem hk)⟩, hs⟩, ?_⟩, ?_⟩
    · change (L i x).re = 0
      rw [he, Complex.zero_re]
    · change (L i x).im = 0
      rw [he, Complex.zero_im]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
