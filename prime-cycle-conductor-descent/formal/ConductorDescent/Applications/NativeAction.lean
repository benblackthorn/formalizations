module

public import ConductorDescent.Applications.NativeReflection
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Independent changes of coordinates on a word

Each placement consists of an optional reflection, a nonzero
time multiplier, a translation and a choice of digit multiplier.
The admissible digit multipliers here are one and three.
-/

public section

namespace ConductorDescent.Nineteen

/-- Multiplication by one or three. -/
@[expose]
def letter (b : Bool) (d : ZMod 5) := if b then 3*d else d

/-- The inverse digit change. -/
@[expose]
def undo (b : Bool) (d : ZMod 5) := if b then 2*d else d

/-- The translated and dilated word. -/
@[expose]
def place (u : Word) (a c : ZMod 19) (b s : Bool) : Word :=
  fun i => letter b (reflect u s (a*(i-c)))

theorem letter_eq (b : Bool) (d e : ZMod 5) : letter b d = e ↔ d = undo b e := by
  revert b d e
  decide

theorem undo_letter (b : Bool) (d : ZMod 5) : undo b (letter b d) = d :=
  ((letter_eq b _ _).mp rfl).symm

private theorem letter_sub (b : Bool) (d e : ZMod 5) :
    letter b d - letter b e = letter b (d-e) := by
  cases b <;> simp [letter, mul_sub]

private theorem undo_zero (b : Bool) (d : ZMod 5) : undo b d = 0 ↔ d = 0 := by
  revert b d
  decide

variable {a : ZMod 19}

theorem hist_place (u : Word) (ha : a ≠ 0) (c : ZMod 19) (b s : Bool)
    (t : ZMod 19) (d : ZMod 5) :
    hist (place u a c b s) t d = hist u (a*t) (undo b d) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let e := (Equiv.subRight c).trans (Equiv.mulLeft₀ a ha)
  rw [← hist_reflect u s, hist, hist, ← e.sum_comp (fun i =>
    if reflect u s (i + a*t) - reflect u s i = undo b d then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : e i = a*(i-c) := rfl
  simp only [he, place, letter_sub, letter_eq, add_sub_right_comm i t c, mul_add]

theorem Flat.place {u : Word} (h : Flat u) (ha : a ≠ 0) (c : ZMod 19) (b s : Bool) :
    Flat (Nineteen.place u a c b s) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let e := (Equiv.subRight c).trans (Equiv.mulLeft₀ a ha)
  intro d
  have hd := h.reflect s (undo b d)
  rw [sites, Finset.card_filter, ← e.sum_comp] at hd
  rw [sites, Finset.card_filter]
  have he (i) : e i = a*(i-c) := rfl
  simp only [he, undo_zero] at hd
  change (∑ i : ZMod 19, if letter b (Nineteen.reflect u s (a*(i-c))) = d then 1 else 0 : ℕ) +
    (if d = 0 then 1 else 0) = 4
  simp only [letter_eq]
  exact hd

end ConductorDescent.Nineteen
