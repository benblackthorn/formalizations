module

public import PSPrograms

/-! Paths, evaluation and dependence on the queries before and after a branch. -/

public section
noncomputable section
open Classical
namespace PolynomialSums
namespace Program

open Function Relation

variable {n s : ℕ} {P : Program n s} {u v : Fin s} {a : F} {x y : V n}

theorem Edge.lt (h : P.Edge u v) : u < v := by
  obtain ⟨b, hb⟩ := h
  exact P.forward u b v hb

theorem path_le (h : ReflTransGen P.Edge u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans e.lt.le

theorem Reachable.next (h : P.Reachable u) (e : P.Edge u v) : P.Reachable v := by
  obtain ⟨r, hr, path⟩ := h
  exact ⟨r, hr, path.tail e⟩

theorem ancestors_mono (e : P.Edge u v) : P.ancestors u ⊆ P.ancestors v :=
  fun _ h => ⟨h.1, h.2.tail e⟩

theorem ancestors_root (hr : P.root = .inl u) : P.ancestors u = {u} := by
  ext w
  constructor
  · rintro ⟨⟨r, h, hw⟩, hu⟩
    have : r = u := Sum.inl.inj (h.symm.trans hr)
    subst r
    exact le_antisymm (path_le hu) (path_le hw)
  · rintro (rfl : w = u)
    exact ⟨⟨_, hr, .refl⟩, .refl⟩

private theorem iterate_internal {z : Fin s ⊕ F} {i : ℕ}
    (hi : (P.step x)^[i] z = .inl u) :
    i ≤ u.val ∧ ∃ r : Fin s, z = .inl r ∧ ReflTransGen P.Edge r u := by
  induction i generalizing u with
  | zero => exact ⟨Nat.zero_le _, u, hi, .refl⟩
  | succ i ih =>
    rw [iterate_succ_apply'] at hi
    cases hz : (P.step x)^[i] z with
    | inr c => rw [hz, step] at hi; contradiction
    | inl w =>
      rw [hz, step] at hi
      obtain ⟨hle, r, hr, hpath⟩ := ih hz
      have e : P.Edge w u := ⟨_, hi⟩
      exact ⟨Nat.lt_of_le_of_lt hle e.lt, r, hr, hpath.tail e⟩

theorem Traverses.reachable (h : P.Traverses u a x) : P.Reachable u := by
  obtain ⟨i, hi⟩ := h.1
  exact (iterate_internal hi).2

variable (P)

/-- Every start vertex reaches its output sink after at most `s` steps. -/
theorem iterate_runFrom (x : V n) (z : Fin s ⊕ F) :
    (P.step x)^[s] z = .inr (P.runFrom x z) := by
  unfold runFrom
  cases hz : (P.step x)^[s] z with
  | inl w => exact absurd (iterate_internal hz).1 (Nat.not_le.mpr w.isLt)
  | inr _ => rfl

theorem runFrom_inr (x : V n) (c : F) : P.runFrom x (.inr c) = c := by
  unfold runFrom
  rw [iterate_fixed (show P.step x (.inr c) = .inr c from rfl)]
  rfl

theorem runFrom_step (x : V n) (z : Fin s ⊕ F) :
    P.runFrom x (P.step x z) = P.runFrom x z := by
  apply Sum.inr.inj (α := Fin s)
  rw [← P.iterate_runFrom, ← iterate_succ_apply, iterate_succ_apply', P.iterate_runFrom]
  rfl

theorem runFrom_inl (x : V n) (u : Fin s) :
    P.runFrom x (.inl u) = P.runFrom x (P.branch u (P.query u x)) :=
  (P.runFrom_step x (.inl u)).symm

variable {P}

theorem Traverses.run_eq (h : P.Traverses u a x) :
    P.run x = P.runFrom x (P.branch u a) := by
  obtain ⟨⟨i, hi⟩, rfl⟩ := h
  have eq : ∀ j : ℕ, P.runFrom x ((P.step x)^[j] P.root) = P.run x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', P.runFrom_step, ih]
  rw [← P.runFrom_inl, ← hi, eq]

private theorem iterate_ancestors {i : ℕ}
    (hi : (P.step x)^[i] P.root = .inl u)
    (heq : ∀ w ∈ P.ancestors u, P.query w x = P.query w y) :
    (P.step y)^[i] P.root = .inl u := by
  induction i generalizing u with
  | zero => exact hi
  | succ i ih =>
    rw [iterate_succ_apply'] at hi ⊢
    cases hz : (P.step x)^[i] P.root with
    | inr c => rw [hz, step] at hi; contradiction
    | inl w =>
      rw [hz, step] at hi
      have e : P.Edge w u := ⟨_, hi⟩
      have hw : w ∈ P.ancestors u := ⟨(iterate_internal hz).2, .single e⟩
      rw [ih hz (fun j hj => heq j (ancestors_mono e hj)), step, ← heq w hw, hi]

/-- A branch is taken on every input that agrees on all queries up to that branch. -/
theorem Traverses.congr (h : P.Traverses u a x)
    (heq : ∀ w ∈ P.ancestors u, P.query w x = P.query w y) : P.Traverses u a y := by
  obtain ⟨i, hi⟩ := h.1
  exact ⟨⟨i, iterate_ancestors hi heq⟩, (heq u ⟨h.reachable, .refl⟩).symm.trans h.2⟩

/-- Agreement on all queries reachable from a vertex fixes the output from there. -/
theorem runFrom_congr (heq : ∀ w ∈ P.descendants u, P.query w x = P.query w y) :
    P.runFrom x (.inl u) = P.runFrom y (.inl u) := by
  have eq : ∀ i : ℕ, (P.step x)^[i] (.inl u) = (P.step y)^[i] (.inl u) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
      cases hz : (P.step x)^[i] (.inl u) with
      | inr _ => rfl
      | inl w =>
        obtain ⟨r, hr, hw⟩ := (iterate_internal hz).2
        cases hr
        rw [step, step, heq w hw]
  unfold runFrom
  rw [eq s]

end Program
end PolynomialSums
