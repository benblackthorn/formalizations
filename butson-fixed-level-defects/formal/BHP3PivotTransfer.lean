module

public import BHP3PivotInverse

public section

/- Equal nullities of the same displayed rows over two fields. -/
namespace BHP3Rect.Pivot

variable {R I K L V W : Type} [Fintype R] [Fintype I] [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

theorem transfer (σ : K →+* L) (M : R → I → K)
    (e : V ≃ₗ[K] (I → K)) (f : W ≃ₗ[L] (I → L))
    (T : Submodule K V) (U : Submodule L W)
    (hT : ∀ x, x ∈ T ↔ ∀ j, dot (RingHom.id K) (M j) (e x) = 0)
    (hU : ∀ y, y ∈ U ↔ ∀ j, dot σ (M j) (f y) = 0) :
    Module.finrank K T = Module.finrank L U := by
  classical
  obtain ⟨s,E,h⟩ := chart M Finset.univ
  have t := coordinates h (RingHom.id K) e T (by
    intro x
    simpa using hT x)
  have u := coordinates h σ f U (by
    intro y
    simpa using hU y)
  rw [t.finrank_eq,u.finrank_eq,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]

end BHP3Rect.Pivot
