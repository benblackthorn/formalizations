module

public import ConductorDescent.Further.AtFortyFour.Lifts.Steps
public import ConductorDescent.Further.AtFortyFour.Fibres.Layouts

/-!
# What remains when the variation coordinates vanish

On an ordinary layout each base site returns to zero, and every
moving site returns to the same value as its anchor in that fibre.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Pack Finset

/-- The fixed first-digit word of the selected layout. -/
@[expose]
def marks (p : Case) (x : Site) : ZMod 3 := pattern p x.1 x.2

/-- The second digit is zero at base sites and constant on the moving sites of each fibre. -/
abbrev Uniform (w h : Board) :=
  ∃ a : I → ZMod 3, ∀ x, h x = if w x = 0 then 0 else a x.1

/-- The site at the translate origin of fibre `c` in the chosen layout. -/
@[expose]
def anchor (p : Case) (c : I) : Site := (c,offset (shifts p c))

/-- The form has no constant term and uses only coordinates one through `d`. -/
@[expose]
def within (d : ℕ) (x : Pack) : Prop :=
  x.read 0 = 0 ∧ x.occupied < 2^(d+1)

instance (d : ℕ) (x : Pack) : Decidable (within d x) := by unfold within; infer_instance

theorem within_zero {d : ℕ} {x : Pack} (h : within d x) {v : ℕ → ZMod 3}
    (zero : ∀ i, 0 < i → i ≤ d → v i = 0) :
    (Reader.linear 32 v).val x = 0 := by
  simp only [Reader.linear]
  apply sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · rw [hi, h.1, zero_mul]
  by_cases le : i ≤ d
  · rw [zero _ (by omega) le, mul_zero]
  have z : x.read i = 0 := by
    rw [read_zero, ← Nat.mod_eq_of_lt h.2, Nat.testBit_mod_two_pow,
      decide_eq_false (by omega : ¬i < d+1), Bool.false_and]
  rw [z, zero_mul]

/-- Each base form and each deviation from a moving anchor uses only the first `d` variation
coordinates. -/
@[expose]
def regular (d : ℕ) (p : Case) (c : Change) : Prop :=
  ∀ x, within d (sub (c.forms x) (if marks p x = 0 then empty else c.forms (anchor p x.1)))

instance (d : ℕ) (p : Case) (c : Change) : Decidable (regular d p c) := by
  unfold regular
  infer_instance

/-- The grid assigns coordinates one through `d` and their columns are all zero. -/
abbrev Grid.Flat (g : Grid) (d : ℕ) :=
  d < g.count ∧ ∀ a : Fin d, (g.col (a.val+1)).occupied = 0

theorem Grid.flat_zero {g : Grid} {v : ℕ → ZMod 3} {d a : ℕ} (h : g.holds v a)
    (all : g.Flat d) : ∀ i, 0 < i → i ≤ d → v i = 0 := by
  rintro (_|i) pos le
  · omega
  rw [← h.2 _ (lt_of_le_of_lt le all.1), read_zero, all.2 ⟨i,le⟩]
  simp

theorem uniform_of_flat {p : Case} {d : ℕ} {k : Bool} {h : Board} {c : Change}
    (valid : ∀ i : Fin 44, c.agrees k (marks p) i.val)
    (eq : Rules k false (marks p) h) (basis : regular d p c) {g : Grid}
    (live : ∃ a, g.holds (c.params h) a) (all : g.Flat d) : Uniform (marks p) h := by
  obtain ⟨a,ha⟩ := live
  refine ⟨fun i => h (anchor p i),fun x => ?_⟩
  have zero := within_zero (basis x) (Grid.flat_zero ha all)
  rw [Reader.minus, c.reconstruct valid eq x,
    apply_ite (Reader.linear 32 (c.params h)).val, Reader.zero, c.reconstruct valid eq,
    sub_eq_zero] at zero
  exact zero

theorem Grid.empty {g : Grid} {v : ℕ → ZMod 3} (live : ∃ a, g.holds v a)
    (dead : g.width = 0) : False := by
  obtain ⟨a,ha,_⟩ := live
  omega

end Lift

end ConductorDescent.FortyFour
