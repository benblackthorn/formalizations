module

public import ConductorDescent.Applications.PooledAddress
public import ConductorDescent.Applications.PooledSchedules

/-!
# Every feasible inventory has a bit in the table

The two marks have already used one slot each. Removing the first
class leaves the budgets for the tail. Its lower bound of two
slots per class is exactly the upper test on the removed totals.
-/

public section

namespace ConductorDescent.Pooled

/-- Number of slots in both orientations of a class. -/
@[expose]
def pair (W : ℕ → ℕ → ℕ) (r i : ℕ) : ℕ := W r i + W r (25 - i)

/-- Number of slots at the nonzero classes in a list. -/
@[expose]
def used (W : ℕ → ℕ → ℕ) (r : ℕ) (x : List ℕ) : ℕ := (x.map (pair W r)).sum

/-- A feasible inventory given the two budgets before adding the marks. -/
structure Fits (W : ℕ → ℕ → ℕ) (x : List ℕ) (a b : ℕ) : Prop extends Positive x where
  mark : ∀ r < 2, 0 < W r 0
  first : W 0 0 + used W 0 x = a + 1
  second : W 1 0 + used W 1 x = b + 1
  twice : ∀ i ∈ x, 2 ≤ pair W 0 i + pair W 1 i

/-- All location queries about x read the indicated inventory. -/
@[expose]
def Describes (W : ℕ → ℕ → ℕ) (x : List ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ r < 2, ∀ i ∈ signed x, c (addr x r i) = W r i

variable {W : ℕ → ℕ → ℕ} {x : List ℕ} {a b d : ℕ}

theorem used_cons (W : ℕ → ℕ → ℕ) (r d : ℕ) (x : List ℕ) :
    used W r (d :: x) = pair W r d + used W r x := by simp [used]

theorem lower (h : ∀ i ∈ x, 2 ≤ pair W 0 i + pair W 1 i) :
    2 * x.length ≤ used W 0 x + used W 1 x := by
  induction x with
  | nil => simp
  | cons d x ih =>
    have := h d List.mem_cons_self
    specialize ih (fun i hi => h i (List.mem_cons_of_mem d hi))
    rw [used_cons, used_cons, List.length_cons]
    omega

private theorem Fits.tail (h : Fits W (d :: x) a b) :
    pair W 0 d ≤ a ∧ pair W 1 d ≤ b ∧
    Fits W x (a - pair W 0 d) (b - pair W 1 d) := by
  have h₁ := h.mark 0 (by decide)
  have h₂ := h.mark 1 (by decide)
  have ha := h.first
  have hb := h.second
  rw [used_cons] at ha hb
  exact ⟨by omega, by omega, h.toPositive.tail, h.mark, by omega, by omega,
    fun i hi => h.twice i (List.mem_cons_of_mem d hi)⟩

private theorem Describes.cons {c : ℕ → ℕ} (hc : Describes W x c)
    (h : Positive (d :: x)) :
    Describes W (d :: x) (fun j => if j < 4 then
      entry j (pair W 0 d) (pair W 1 d) (W 0 d) (W 1 d) else c (j - 4)) := by
  intro r hr i hi
  rcases signed_cons.mp hi with rfl | rfl | hi
  · rw [h.addr_pos]
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> rfl
  · rw [h.addr_neg]
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [entry, pair]
  simp only [h.addr_tail _ hi, show ¬addr x r i + 4 < 4 by omega, ite_false, Nat.add_sub_cancel]
  exact hc r hr i hi

theorem packing (h : Fits W x a b) :
    ∃ c, Realizes (table x.length a b) c ∧ Describes W x c := by
  induction x generalizing a b with
  | nil =>
    refine ⟨_, realize_zero a b, fun r hr i hi => ?_⟩
    obtain rfl : i = 0 := by simpa [signed] using hi
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · simpa [addr, used] using h.first.symm
    simpa [addr, used] using h.second.symm
  | cons d x ih =>
    obtain ⟨ha, hb, ht⟩ := h.tail
    have h₁ := h.first
    have h₂ := h.second
    have h₃ := h.mark 0 (by decide)
    have h₄ := h.mark 1 (by decide)
    obtain ⟨c, hc, he⟩ := ih ht
    have hu : 2 * x.length + pair W 0 d + pair W 1 d ≤ a + b := by
      have := lower ht.twice
      rw [used_cons] at h₁ h₂
      omega
    exact ⟨_, realize_succ hc ha hb (h.twice d List.mem_cons_self) hu
      (Nat.le_add_right _ _) (Nat.le_add_right _ _), he.cons h.toPositive⟩

end ConductorDescent.Pooled
