module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! A finite collection of proper complex linear hyperplanes has a common exterior point. -/

public section

namespace RF.FiniteHyperplane

/-- Simultaneously avoid the zeros of the given nonzero forms, on the original vector space. -/
theorem exists_forall_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [Finite ι] (L : ι → E →ₗ[ℂ] ℂ) (hL : ∀ i, L i ≠ 0) :
    ∃ x : E, ∀ i, L i x ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have aux (s : Finset ι) : ∃ x : E, ∀ i ∈ s, L i x ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ : ∃ y : E, L i y ≠ 0 := by
        apply Classical.byContradiction
        intro h
        apply hL i
        apply LinearMap.ext
        intro z
        rw [LinearMap.zero_apply]
        exact Classical.byContradiction (fun hz => h ⟨z, hz⟩)
      let bad : ι → ℂ := fun j => -(L j x) / L j y
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert i s).image bad)
      refine ⟨x + t • y, ?_⟩
      intro j hj hz
      rw [(L j).map_add, (L j).map_smul, smul_eq_mul] at hz
      by_cases hjy : L j y = 0
      · have hji : j ≠ i := by
          intro h
          subst j
          exact hy hjy
        have hjx := hx j ((Finset.mem_insert.mp hj).resolve_left hji)
        exact hjx (by simpa only [hjy, mul_zero, add_zero] using hz)
      · have htj : t = bad j := (eq_div_iff hjy).2 (calc
          t * L j y = (L j x + t * L j y) - L j x := by ring
          _ = -(L j x) := by rw [hz, zero_sub])
        apply ht
        rw [htj]
        exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  obtain ⟨x, hx⟩ := aux Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩

end RF.FiniteHyperplane
