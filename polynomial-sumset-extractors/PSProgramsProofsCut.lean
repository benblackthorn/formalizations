module

public import PSPrograms
import PSProgramsProofsBasic
import Mathlib.Algebra.Field.ZMod

/-! Partitioning inputs by the first branch that leaves a set of vertices. -/

public section
noncomputable section
open Classical
namespace PolynomialSums
namespace Program

open Function

variable {n s : ℕ} (P : Program n s) (early : Fin s → Prop)

/-- A branch from an early vertex to a sink or to a vertex outside the early set. -/
@[expose] def Crosses (e : Fin s × F) : Prop :=
  early e.1 ∧ ∀ v : Fin s, P.branch e.1 e.2 = .inl v → ¬ early v

/-- The inputs that cross the cut on the specified branch. -/
@[expose] def cutPart (e : Fin s × F) : Finset (V n) :=
  Finset.univ.filter fun x => P.Crosses early e ∧ P.Traverses e.1 e.2 x

variable {P early} {r : Fin s}

theorem mem_cutPart {e : Fin s × F} {x : V n} :
    x ∈ P.cutPart early e ↔ P.Crosses early e ∧ P.Traverses e.1 e.2 x :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem last_early (p : ℕ → Prop) (first : p 0) (last : ∃ j, ¬ p j)
    (back : ∀ i, p (i + 1) → p i) : ∃! i, p i ∧ ¬ p (i + 1) := by
  have mono : ∀ {i j}, i ≤ j → p j → p i := by
    intro i j hij
    induction hij with
    | refl => exact id
    | step _ ih => exact fun h => ih (back _ h)
  have hs := Nat.find_spec last
  cases hm : Nat.find last with
  | zero => exact False.elim (hs (hm.symm ▸ first))
  | succ i =>
    rw [hm] at hs
    have hi : p i := not_not.mp (Nat.find_min last (hm.symm ▸ Nat.lt_succ_self i))
    refine ⟨i, ⟨hi, hs⟩, ?_⟩
    intro j hj
    exact le_antisymm (le_of_not_gt fun h => hs (mono h hj.1))
      (le_of_not_gt fun h => hj.2 (mono h hi))

/-- If the root is early and the early set is closed under predecessors, each
input takes exactly one branch out of the early set. -/
theorem existsUnique_cutPart (hr : P.root = .inl r) (first : early r)
    (back : ∀ u v, P.Edge u v → early v → early u) (x : V n) :
    ∃! e, x ∈ P.cutPart early e := by
  let p := fun i : ℕ => ∃ u : Fin s, (P.step x)^[i] P.root = .inl u ∧ early u
  have ends : ¬ p s := by
    rintro ⟨w, hw, _⟩
    rw [P.iterate_runFrom] at hw
    contradiction
  have pred : ∀ i, p (i + 1) → p i := by
    rintro i ⟨v, hv, hev⟩
    rw [iterate_succ_apply'] at hv
    cases h : (P.step x)^[i] P.root with
    | inr c => rw [h, step] at hv; contradiction
    | inl u =>
      rw [h, step] at hv
      exact ⟨u, h, back u v ⟨_, hv⟩ hev⟩
  obtain ⟨i, ⟨⟨u, hu, heu⟩, hn⟩, unique⟩ :=
    last_early p ⟨r, hr, first⟩ ⟨s, ends⟩ pred
  refine ⟨(u, P.query u x), mem_cutPart.mpr ⟨⟨heu, ?_⟩, ⟨i, hu⟩, rfl⟩, ?_⟩
  · intro v hv hev
    apply hn
    exact ⟨v, by rw [iterate_succ_apply', hu, step, hv], hev⟩
  · rintro ⟨w, a⟩ hw
    obtain ⟨⟨hew, out⟩, ⟨j, hj⟩, ha⟩ := mem_cutPart.mp hw
    have hji : j = i := by
      refine unique j ⟨⟨w, hj, hew⟩, ?_⟩
      rintro ⟨v, hv, hev⟩
      rw [iterate_succ_apply', hj, step, ha] at hv
      exact out v hv hev
    subst j
    have hwu : w = u := Sum.inl.inj (hj.symm.trans hu)
    subst w
    exact Prod.ext rfl ha.symm

/-- Summation over a cut counts each input exactly once, including when the two
answers at a vertex have the same child. -/
theorem sum_cutPart (hr : P.root = .inl r) (first : early r)
    (back : ∀ u v, P.Edge u v → early v → early u)
    {M : Type*} [AddCommMonoid M] (f : V n → M) :
    ∑ e, ∑ x ∈ P.cutPart early e, f x = ∑ x, f x := by
  simp only [cutPart, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨e, he, huniq⟩ := existsUnique_cutPart hr first back x
  rw [Fintype.sum_eq_single e, ite_eq_left (mem_cutPart.mp he)]
  intro e' hne
  exact ite_eq_right fun h => hne (huniq e' (mem_cutPart.mpr h))

open Module

theorem past_mono {u v : Fin s} (e : P.Edge u v) : P.past u ≤ P.past v :=
  Submodule.span_mono (Set.image_mono (ancestors_mono e))

/-- For `k ≤ n`, a vertex is before the cut if its past leaves at least `k` dimensions free. -/
@[expose] def beforeRankCut (P : Program n s) (k : ℕ) (u : Fin s) : Prop :=
  finrank F (P.past u) ≤ n - k

theorem beforeRankCut_back (P : Program n s) (k : ℕ) (u v : Fin s) (e : P.Edge u v)
    (hv : P.beforeRankCut k v) : P.beforeRankCut k u :=
  (Submodule.finrank_mono (past_mono e)).trans hv

private theorem rank_one_le (q : V n →ₗ[F] F) :
    finrank F (Submodule.span F {q}) ≤ 1 := by
  simpa only [Set.toFinset_singleton, Finset.card_singleton] using
    (finrank_span_le_card (R := F) ({q} : Set (V n →ₗ[F] F)))

variable {k : ℕ}

theorem beforeRankCut_root (hr : P.root = .inl r) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    P.beforeRankCut k r := by
  rw [beforeRankCut, past, ancestors_root hr, Set.image_singleton]
  exact (rank_one_le _).trans (by omega)

private theorem rank_future_le (strong : P.IsStrong) {v : Fin s}
    (hv : P.Reachable v) (late : ¬ P.beforeRankCut k v) :
    finrank F (P.future v) ≤ k := by
  have hdim : finrank F (V n →ₗ[F] F) = n := by
    change finrank F (Dual F (V n)) = n
    rw [Subspace.dual_finrank_eq, finrank_pi, Fintype.card_fin]
  have hsum := (P.past v).finrank_sup_add_finrank_inf_eq (P.future v)
  have hsup := (P.past v ⊔ P.future v).finrank_le
  rw [hdim] at hsup
  rw [strong.2 v hv] at hsum
  have hcur := rank_one_le (P.query v)
  unfold beforeRankCut at late
  omega

/-- On a nonempty part, the past determines membership. The future of the
child determines the output and has dimension at most `k`. -/
theorem cutPart_spans (strong : P.IsStrong) {e : Fin s × F}
    (hne : (P.cutPart (P.beforeRankCut k) e).Nonempty) :
    ∃ W : Submodule F (V n →ₗ[F] F), Disjoint (P.past e.1) W ∧
      finrank F (P.past e.1) ≤ n - k ∧ finrank F W ≤ k ∧
      (∀ x ∈ P.cutPart (P.beforeRankCut k) e, ∀ y : V n,
        (∀ q ∈ P.past e.1, q x = q y) → y ∈ P.cutPart (P.beforeRankCut k) e) ∧
      (∀ x ∈ P.cutPart (P.beforeRankCut k) e, ∀ y ∈ P.cutPart (P.beforeRankCut k) e,
        (∀ q ∈ W, q x = q y) → P.run x = P.run y) := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨cross, visit⟩ := mem_cutPart.mp hz
  have stable : ∀ x ∈ P.cutPart (P.beforeRankCut k) e, ∀ y : V n,
      (∀ q ∈ P.past e.1, q x = q y) → y ∈ P.cutPart (P.beforeRankCut k) e := by
    intro x hx y eq
    refine mem_cutPart.mpr ⟨cross, (mem_cutPart.mp hx).2.congr ?_⟩
    exact fun w hw => eq _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  cases hchild : P.branch e.1 e.2 with
  | inr c =>
    refine ⟨⊥, disjoint_bot_right, cross.1, ?_, stable, ?_⟩
    · rw [finrank_bot]
      exact Nat.zero_le _
    · intro x hx y hy _
      rw [(mem_cutPart.mp hx).2.run_eq, (mem_cutPart.mp hy).2.run_eq, hchild,
        runFrom_inr, runFrom_inr]
  | inl v =>
    have edge : P.Edge e.1 v := ⟨e.2, hchild⟩
    have dim := rank_future_le strong (visit.reachable.next edge) (cross.2 v hchild)
    refine ⟨P.future v, strong.1 _ _ edge, cross.1, dim, stable, ?_⟩
    intro x hx y hy eq
    rw [(mem_cutPart.mp hx).2.run_eq, (mem_cutPart.mp hy).2.run_eq, hchild]
    exact runFrom_congr fun w hw => eq _ (Submodule.subset_span ⟨w, hw, rfl⟩)

end Program
end PolynomialSums
