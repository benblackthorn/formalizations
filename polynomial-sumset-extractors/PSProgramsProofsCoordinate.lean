module

public import PolynomialSums

/-! Strong read-once conditions for adaptive coordinate queries. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem disjoint_coordinate_spans {n s : ℕ} (P : Program n s)
    (i : Fin s → Fin n) (hi : ∀ u, P.query u = LinearMap.proj (i u))
    {A B : Set (Fin s)} (h : Disjoint (i '' A) (i '' B)) :
    Disjoint (Submodule.span F (P.query '' A)) (Submodule.span F (P.query '' B)) := by
  let b := (Pi.basisFun F (Fin n)).dualBasis
  have eq : P.query = b ∘ i := by
    funext u
    apply LinearMap.ext
    intro x
    rw [hi, LinearMap.proj_apply, Function.comp_apply]
    exact (((Pi.basisFun F (Fin n)).dualBasis_apply (i u) x).trans
      (Pi.basisFun_repr F (Fin n) x (i u))).symm
  rw [eq, Set.image_comp, Set.image_comp]
  exact b.linearIndependent.disjoint_span_image h

/-- A coordinate that occurs strictly before a vertex cannot occur again on
any continuation from that vertex, even when the order depends on the path. -/
theorem strong_of_coordinate_edges {n s : ℕ} (P : Program n s)
    (i : Fin s → Fin n) (hi : ∀ u, P.query u = LinearMap.proj (i u))
    (edges : ∀ u v, P.Edge u v → Disjoint (i '' P.ancestors u) (i '' P.descendants v)) :
    P.IsStrong := by
  refine ⟨fun u v e => disjoint_coordinate_spans P i hi (edges u v e), ?_⟩
  intro v hv
  let A := P.ancestors v \ {v}
  have hd : Disjoint (i '' A) (i '' P.descendants v) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, ⟨⟨hu, path⟩, hne⟩, rfl⟩ h
    rcases path.cases_tail with heq | ⟨w, hw, e⟩
    · exact hne heq.symm
    · exact Set.disjoint_left.mp (edges w v e) ⟨u, ⟨hu, hw⟩, rfl⟩ h
  have disj : Disjoint (Submodule.span F (P.query '' A)) (P.future v) :=
    disjoint_coordinate_spans P i hi hd
  have ha : P.ancestors v = insert v A := by
    ext u
    constructor
    · intro h
      by_cases he : u = v
      · exact Or.inl he
      · exact Or.inr ⟨h, he⟩
    · rintro (rfl | h)
      · exact ⟨hv, .refl⟩
      · exact h.1
  have le : Submodule.span F {P.query v} ≤ P.future v :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨v, .refl, rfl⟩)
  rw [Program.past, ha, Set.image_insert_eq, Submodule.span_insert,
    sup_inf_assoc_of_le _ le, disj.eq_bot, sup_bot_eq]

end PolynomialSums
