module

public import ConductorDescent.Applications.PooledChoices
import Mathlib.Basic.Logic.Basic

/-!
# Adding a class to the schedule

The remaining slot budget bounds the possible totals at the
current class. Any feasible choice followed by a reading on the
shorter list gives a reading on the whole list.
-/

public section

namespace ConductorDescent.Pooled

variable {a b x y s t k : ℕ} {c : ℕ → ℕ}

private theorem small_eq (f : ℕ → ℕ × ℕ × ℕ) (i : ℕ) : small f i = f i := by
  unfold small
  split <;> rfl

theorem lookup_eq (k i : ℕ) : lookup k i = table k 5 5 i := by
  rw [lookup, small_eq]
  dsimp only
  split <;> rfl

private def region (k a b x y : ℕ) : ℕ → ℕ × ℕ × ℕ :=
  if 2 ≤ x + y ∧ 2 * k + x + y ≤ a + b then
    splitTotals x y (table k (a - x) (b - y))
  else fun _ => (0, 0, 0)

private theorem add_region (k a b : ℕ) :
    table (k + 1) a b =
      withSections (fun x => withSections (region k a b x) (b + 1)) (a + 1) := by
  funext j
  rw [table]
  simp only [small_eq, withSections, region, splitTotals, ite_apply]

private theorem common_region
    (h : ∀ a b, Common (table k a b)) (a b x y : ℕ) :
    Common (region k a b x y) := by
  unfold region
  split
  · exact (h _ _).splitTotals _ _
  exact ⟨fun _ _ _ => by simp, fun _ => rfl⟩

private theorem common_table (k a b : ℕ) : Common (table k a b) := by
  induction k generalizing a b with
  | zero =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [table]
      exact bounded_uniform _ _
    simp only [table, uniform]
  | succ k ih =>
    rw [add_region]
    exact common_sections (fun x => common_sections (common_region ih a b x) _) _

theorem realize_zero (a b : ℕ) :
    Realizes (table 0 a b) (fun j => if j = 0 then a + 1 else b + 1) := by
  refine ⟨0, fun j => ?_⟩
  rw [table]
  exact read_uniform Nat.zero_lt_one _

theorem realize_succ (h : Realizes (table k (a - x) (b - y)) c)
    (ha : x ≤ a) (hb : y ≤ b) (hl : 2 ≤ x + y) (hu : 2 * k + x + y ≤ a + b)
    (hs : s ≤ x) (ht : t ≤ y) :
    Realizes (table (k + 1) a b)
      (fun j => if j < 4 then entry j x y s t else c (j - 4)) := by
  rw [add_region]
  have hr := common_region (common_table k) a b
  apply realize_sections (F := fun i => withSections (region k a b i) (b + 1))
    (fun i => common_sections (hr i) _) (Nat.lt_succ_of_le ha)
  apply realize_sections (hr x) (Nat.lt_succ_of_le hb)
  rw [region, ite_eq_left ⟨hl, hu⟩]
  exact realize_split (common_table _ _ _) h hs ht

end ConductorDescent.Pooled
