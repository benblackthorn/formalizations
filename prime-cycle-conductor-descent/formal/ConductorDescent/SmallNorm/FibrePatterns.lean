module

public import ConductorDescent.SmallNorm.FibreProgram

/-!
# The eighteen projected inventories

The first seven cases come from the positive row. The next nine
use a punctured triangle and a collapsed pentagon. The last two
are the remaining patterns of the row with a punctured pentagon.
The two masks specify freely oriented triples of counts and
repeated triples of counts.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

/-- Initial symbol, number of cosets, histogram, and the two symmetry masks. -/
@[expose]
def seed : Fin 18 → Pattern := ![
  ⟨1, 1, 0x334, 0, 0⟩,
  ⟨1, 2, 0x111223, 2, 0⟩,
  ⟨1, 2, 0x222112, 2, 0⟩,
  ⟨1, 3, 0x111111112, 6, 4⟩,
  ⟨0, 2, 0x333001, 2, 0⟩,
  ⟨0, 3, 0x111222001, 6, 0⟩,
  ⟨0, 4, 0x111111111001, 14, 12⟩,
  ⟨1, 1, 0x226, 0, 0⟩,
  ⟨0, 1, 0x271, 0, 0⟩,
  ⟨0, 1, 0x721, 0, 0⟩,
  ⟨1, 2, 0x111115, 2, 0⟩,
  ⟨2, 2, 0x111160, 2, 0⟩,
  ⟨1, 2, 0x111610, 2, 0⟩,
  ⟨0, 2, 0x5221, 0, 0⟩,
  ⟨1, 2, 0x116110, 0, 0⟩,
  ⟨1, 3, 0x111005110, 4, 0⟩,
  ⟨0, 2, 0x222004, 2, 0⟩,
  ⟨0, 3, 0x111111004, 6, 4⟩]

/-- Premises for combining independently checked prefixes. -/
@[expose]
def branches (p : Pattern) (f : ℕ → Bool) (n r w : ℕ) : List ℕ → Prop
  | [] => True
  | i :: l => walk p f n (r - 16 ^ i) (w + i * 16 ^ (9 - n)) = true ∧ branches p f n r w l

theorem descend {p : Pattern} {f : ℕ → Bool} {n r w : ℕ} (l : List ℕ)
    (eq : possible p r = l) (parts : branches p f n r w l) :
    walk p f (n + 1) r w = true := by
  rw [walk_succ, eq]
  clear eq
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [branches] at parts
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨parts.1, ih parts.2⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre
