module

public import ConductorDescent.Applications.ArcFrame

/-!
# Multiplying all letters by a common unit

Two has order twenty modulo twenty-five. Read the old row
at the multiplied digit. Applying the same change on the two
sides preserves every comparison.
-/

public section

namespace ConductorDescent.Pentagon.Parity

variable {m : ℕ}

/-- Multiplication by a power of two on the digits. -/
@[expose]
def unit (a : ℕ) : Equiv.Perm (Digit 5) where
  toFun d := 2^a*d
  invFun d := 13^a*d
  left_inv d := by dsimp; rw [← mul_assoc, ← mul_pow, show (13 : Digit 5)*2 = 1 by decide, one_pow,
    one_mul]
  right_inv d := by dsimp; rw [← mul_assoc, ← mul_pow, show (2 : Digit 5)*13 = 1 by decide, one_pow,
    one_mul]

/-- Rotate the units in the argument of a row. -/
@[expose]
def spin (a : ℕ) (F : Frame 5 m) : Frame 5 m := fun j d => F j (2^a*d)

theorem spin_zero (F : Frame 5 m) : spin 0 F = F := by
  funext j d
  simp [spin]

theorem spin_add (a b : ℕ) (F : Frame 5 m) : spin a (spin b F) = spin (a+b) F := by
  funext j d
  rw [spin, spin, spin, pow_add, mul_assoc, mul_left_comm]

theorem spin_period (F : Frame 5 m) : spin 20 F = F := by
  funext j d
  rw [spin, show (2 : Digit 5)^20 = 1 by decide, one_mul]

theorem spin_injective (a : ℕ) : Function.Injective (spin (m := m) a) := by
  intro F G h
  funext j d
  obtain ⟨e, rfl⟩ := (unit a).surjective d
  exact congrFun (congrFun h j) e

theorem spin_parent (a : ℕ) (F : Frame 5 (2*m)) :
    parent (spin a F) = spin a (parent F) := by rfl

theorem mark_mul (a : ℕ) (d : Digit 5) : mark ((2 : Digit 5)^a*d) = mark d := by
  have hh : (2 : Digit 5)^a*d = 0 ↔ d = 0 := by
    have h : unit a d = unit a 0 ↔ d = 0 := (unit a).injective.eq_iff
    change 2^a*d = 2^a*0 ↔ d = 0 at h
    rwa [mul_zero] at h
  simp [mark, hh]

theorem size_spin (a : ℕ) {F : Frame 5 m} (h : Sized F) : Sized (spin a F) :=
  fun j => (Equiv.sum_comp (unit a) (F j)).trans (h j)

theorem good_spin (a : ℕ) {F : Row} (h : Good F) : Good (spin a F) := by
  refine ⟨size_spin a h.1, ?_⟩
  intro d e he
  change stock F (2^a*d) + mark d = stock F (2^a*e) + mark e
  rw [← mark_mul a d, ← mark_mul a e]
  exact h.2 _ _ (by rw [mul_left_comm, he, mul_left_comm])

variable [NeZero m]

theorem charge_spin (a : ℕ) (F : Frame 5 m) (t : ZMod m) (d : Digit 5) :
    charge (spin a F) t d = charge F t (2^a*d) := by
  rw [charge, charge, mark_mul, edge, edge]
  apply congrArg (fun n : ℕ => (n : ℤ) - _)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (unit a) (fun x => F j x * F (j-t) (x-2^a*d))]
  exact Finset.sum_congr rfl fun x _ => by rw [spin, spin, mul_sub]; rfl

theorem link_spin (a : ℕ) {F G : Frame 5 m} (h : Linked F G) :
    Linked (spin a F) (spin a G) := by
  intro j k d e he
  simp only [charge_spin]
  exact h _ _ _ _ (by rw [mul_left_comm, he, mul_left_comm])

end ConductorDescent.Pentagon.Parity
