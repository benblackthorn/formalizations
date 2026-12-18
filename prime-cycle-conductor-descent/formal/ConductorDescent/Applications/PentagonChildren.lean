module

public import ConductorDescent.Applications.PentagonTariff
import ConductorDescent.Applications.PentagonCells

/-!
# Reading the two children of one time column

For either choice of child, the other supplies exactly the
missing multiplicities. This also holds after projecting to
the five colours.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid


variable {s : Stage} {x j a : ℕ}

/-- Multiplicities of the child selected by b. -/
@[expose]
def child (s : Stage) (x : ℕ) (b : Bool) (j d : ℕ) :=
  if b then s.rest x (s.position j d) else s.count x j d

theorem child_add (hx : s.Admits x) (hj : j < s.k) (b : Bool)
    {d : ℕ} (hd : d < s.alphabet) :
    child s x b j d + child s x (!b) j d = s.count (s.source x) j d := by
  have hh := hx.within _ (Stage.position_lt hj hd)
  cases b
  · exact Nat.add_sub_of_le hh
  exact Nat.sub_add_cancel hh

theorem child_size (hx : s.Admits x) (hj : j < s.k) (b : Bool)
    (hd : total (s.count (s.source x) j) s.alphabet = 2*(12/s.k)) :
    total (child s x b j) s.alphabet = 12/s.k := by
  have h₁ : total (child s x false j) s.alphabet = 12/s.k := hx.size _ hj
  cases b
  · exact h₁
  have he : total (child s x false j) s.alphabet + total (child s x true j) s.alphabet =
      total (s.count (s.source x) j) s.alphabet := by
    rw [total_eq, total_eq, total_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d h => child_add hx hj false (Finset.mem_range.mp h)
  omega

theorem projection_eq (s : Stage) (x j a : ℕ) (b : Bool) :
    s.projection x j a b = projected s.q (child s x b j) a := by
  cases b <;> rfl

theorem projected_add (hx : s.Admits x) (hj : j < s.k) (ha : a < 5) (b : Bool) :
    s.projection x j a b + s.projection x j a (!b) =
      projected s.q (s.count (s.source x) j) a := by
  rw [projection_eq, projection_eq, projected, projected, projected,
    total_eq, total_eq, total_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => child_add hx hj b ?_
  rw [Stage.alphabet]
  have := Finset.mem_range.mp hi
  omega

end ConductorDescent.Pentagon.Count
