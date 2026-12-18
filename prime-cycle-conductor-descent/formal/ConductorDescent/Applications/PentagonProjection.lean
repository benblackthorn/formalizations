module

public import ConductorDescent.Applications.PentagonRecord
public import ConductorDescent.Applications.PentagonTurn

/-!
# Projection tests on the two halves

Within one projected letter the full digits form a column
of an array with five entries per row. Translation by twelve
keeps both halves at resolutions two and four, and exchanges
them at resolution eight.
-/

public section

namespace ConductorDescent.Pentagon.Grid

private theorem read_residue (q a d : ℕ) :
    reduce q (↑(a*5+d)) = (↑d : Digit 1) := by
  rw [map_natCast, Nat.cast_add, Nat.cast_mul]
  change (a : ZMod 5) * ↑(5 : ℕ) + ↑d = ↑d
  rw [ZMod.natCast_self, mul_zero, zero_add]

private theorem projected_sum {q k : ℕ} [NeZero q] (F : Frame q k) (j : ZMod k)
    {d : ℕ} (hd : d < 5) :
    projected F j d = ∑ a ∈ Finset.range q, F j (↑(5*a+d)) := by
  rw [projected, cyclic_sum,
    show Finset.range (5*q) = Finset.range (q*5) from congrArg Finset.range (Nat.mul_comm _ _),
    segments]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)]
  · rw [read_residue, ite_eq_left rfl, Nat.mul_comm a 5]
  intro b hb hn
  have he : (↑b : Digit 1) ≠ d := by
    intro hc
    have ht := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hb), ZMod.val_natCast_of_lt hd] at ht
    exact hn ht
  rw [read_residue, ite_eq_right he]

namespace Stage

/-- Index of a child, with the Boolean selecting the second half. -/
def child (k j : ℕ) (b : Bool) : ZMod (2*k) := j + if b then k else 0

private theorem rotation {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 4) (j : ℕ) (b : Bool) :
    child k j b + 12 = child k j (b ^^ (k == 4)) := by
  rw [child, child, add_assoc]
  congr 1
  rcases hk with rfl | rfl | rfl <;> cases b <;> decide +kernel

private theorem reflection {d : ℕ} (hd : d < 5) :
    (↑((5-d)%5) : Digit 1) = -↑d := by
  change (↑((5-d)%5) : ZMod 5) = -↑d
  rw [ZMod.natCast_mod, Nat.cast_sub hd.le, ZMod.natCast_self, zero_sub]

variable {s : Stage} {x j d : ℕ} {F : Frame s.q (2*s.k)}

theorem Represents.project [NeZero s.q] (h : s.Represents x F)
    (hj : j < s.k) (hd : d < 5) (b : Bool) :
    s.projection x j d b = projected F (child s.k j b) d := by
  rw [projection, total_eq, projected_sum F _ hd]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht : 5*a+d < s.alphabet := by
    have := Finset.mem_range.mp ha
    rw [alphabet]
    omega
  cases b
  · simp only [child, Bool.false_eq_true, ite_false, Nat.cast_zero, add_zero]
    exact h.first j hj _ ht
  simp only [child, ite_true]
  exact h.last hj ht

theorem Represents.half [NeZero s.q] (h : s.Represents x F) (b : s.Basis) (ht : Turns F)
    (hj : j < s.k) (hd : d < 5) (u : Bool) :
    s.projection x j d u = s.projection x j ((5-d)%5) (u ^^ (s.k == 4)) := by
  rw [h.project hj hd, h.project hj (Nat.mod_lt _ (by decide)), ← rotation b.resolution,
    reflection hd, ht, neg_neg]

end Stage

end ConductorDescent.Pentagon.Grid
