module

public import PolynomialSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-! Isotropic extension at the boundary for the seventh power. -/

public section
open Module
namespace PolynomialSums.Seventh

/-- Extend the given radical directions to a totally isotropic space of dimension `l`.
The extra unit in the bound is available because the form is alternating. -/
theorem isotropic {n l r : ℕ} (hl : 2 * l ≤ n + r + 1) (hrl : r ≤ l)
    (B : V n →ₗ[F] V n →ₗ[F] F)
    (ha : ∀ x, B x x = 0) (R : Submodule F (V n)) (hr : Module.finrank F R = r)
    (hz : ∀ u ∈ R, ∀ x, B u x = 0) :
    ∃ U : Submodule F (V n), R ≤ U ∧ Module.finrank F U = l ∧
      ∀ u ∈ U, ∀ x ∈ U, B u x = 0 := by
  have extend (k : ℕ) (hk : r ≤ k) (hkl : k ≤ l) :
      ∃ U : Submodule F (V n), R ≤ U ∧ finrank F U = k ∧ U ≤ U.orthogonalBilin B := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨R, le_rfl, hr, fun x _ u hu => hz u hu x⟩
    | succ k _ ih =>
      obtain ⟨U, hRU, hdim, hU⟩ := ih (Nat.le_of_succ_le hkl)
      -- Restricting B to U leaves all of R in its kernel.
      have hlt : U < U.orthogonalBilin B := by
        have hker : R ≤ (LinearMap.ker (B.domRestrict U)).map U.subtype :=
          fun u hu => ⟨⟨u, hRU hu⟩, LinearMap.mem_ker.mpr (LinearMap.ext (hz u hu)), rfl⟩
        have hrad := Submodule.finrank_mono hker
        rw [Submodule.finrank_map_subtype_eq] at hrad
        have hrank := (B.domRestrict U).finrank_range_add_finrank_ker
        rw [LinearMap.range_domRestrict] at hrank
        have hdual : finrank F (U.map B) + finrank F (U.orthogonalBilin B) = n := by
          rw [← Submodule.dualCoannihilator_map_eq_orthogonalBilin,
            Subspace.finrank_add_finrank_dualCoannihilator_eq, finrank_pi, Fintype.card_fin]
        refine lt_of_le_not_ge hU fun hle => ?_
        have := Submodule.finrank_mono hle
        omega
      obtain ⟨v, hv, hvU⟩ := exists_mem_notMem_of_lt hlt
      refine ⟨U ⊔ Submodule.span F {v}, hRU.trans le_sup_left, ?_, ?_⟩
      · rw [Submodule.finrank_sup_span_singleton hvU, hdim]
      · rw [Submodule.orthogonalBilin_sup, Submodule.orthogonalBilin_span_singleton]
        refine le_inf (sup_le hU ?_) (sup_le ?_ ?_)
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv
        · exact fun u hu => LinearMap.mem_ker.mpr (LinearMap.IsAlt.isRefl ha u v (hv u hu))
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (ha v))
  obtain ⟨U, hRU, hdim, hU⟩ := extend l hrl le_rfl
  exact ⟨U, hRU, hdim, fun u hu x hx => hU hx u hu⟩

end PolynomialSums.Seventh
