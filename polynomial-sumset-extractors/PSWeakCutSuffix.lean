module

public import PSCutData
import PSProgramsProofsBasic
import Mathlib.Algebra.Field.ZMod

/-! Stability of the query span along a path in a weak linear branching program. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem stableSuffix_query {N : ℕ} {A : Submodule F (V N →ₗ[F] F)}
    {q : V N →ₗ[F] F} (hq : q ∉ A) (out : F → V N → F)
    (branch : ∀ a, StableSuffix false (A ⊔ Submodule.span F {q}) (out a)) :
    StableSuffix false A (fun i => out (q i) i) := by
  unfold StableSuffix at branch
  choose W disjoint stable _ using branch
  refine ⟨fun i => Submodule.span F {q} ⊔ W (q i) i, ?_, ?_, by simp⟩
  · intro i
    have fresh := Submodule.disjoint_span_singleton_of_notMem hq
    exact fresh.disjoint_sup_right_of_disjoint_sup_left (disjoint (q i) i)
  · intro i j hij
    rw [Submodule.dualCoannihilator_sup_eq] at hij
    have eq : q j = q i := by
      have h := (Submodule.mem_dualCoannihilator _).mp hij.1 q
        (Submodule.mem_span_singleton_self q)
      rwa [map_sub, sub_eq_zero] at h
    obtain ⟨same, value⟩ := stable (q i) i j hij.2
    simp [eq, same, value]

/-- From any reachable vertex of a weak program, the queries along the chosen path
span a space disjoint from the strict past. Agreement on this span fixes it and the output. -/
theorem weak_cut_suffix : WeakCutSuffix := by
  intro N s P weak v
  induction v using WellFoundedGT.induction with
  | ind v ih =>
    intro hv A hA
    simp_rw [P.runFrom_inl]
    have fresh : P.query v ∉ A := fun h => weak v hv (hA h)
    apply stableSuffix_query fresh (fun a i => P.runFrom i (P.branch v a))
    intro a
    cases child : P.branch v a with
    | inr c =>
      refine ⟨fun _ => ⊥, fun _ => disjoint_bot_right, ?_, by simp⟩
      simp [P.runFrom_inr]
    | inl w =>
      have edge : P.Edge v w := ⟨a, child⟩
      apply ih w edge.lt (hv.next edge)
      have past : P.past v ≤ P.strictPast w := by
        refine Submodule.span_mono (Set.image_mono ?_)
        intro u hu
        exact ⟨Program.ancestors_mono edge hu, ((Program.path_le hu.2).trans_lt edge.lt).ne⟩
      refine le_trans (sup_le ?_ ?_) past
      · exact hA.trans (Submodule.span_mono (Set.image_mono fun _ h => h.1))
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.subset_span ⟨v, ⟨hv, .refl⟩, rfl⟩)

end PolynomialSums
