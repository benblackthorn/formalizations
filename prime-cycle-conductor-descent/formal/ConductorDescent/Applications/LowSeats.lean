module

public import ConductorDescent.Applications.LowMultipliers
import ConductorDescent.Applications.LowSupport
public import ConductorDescent.Applications.NativeNormal

/-!
# The multiplicity of a normalized low row

Use the nine square time units only at a strict minimum, and all
four digit units only when the first nonzero skew has been normalized.
A strict orientation of the zero class contributes both directions.
-/

public section

namespace ConductorDescent.Nineteen.Low

open Classical

/-- All local tests required of a proposed low row. -/
structure Candidate (u : Word) : Prop where
  good : Good u
  both : Both u
  centred : centre u 0 = 0
  oriented : zeroCode u ≤ zeroCode (reverse u)
  clock : Free u ∨ Repeated u
  digits : Prompt u ∨ Silent u

/-- The allowed time multipliers on a representative. -/
@[expose]
noncomputable def clocks (u : Word) : Finset (ZMod 19) :=
  if Free u then times else {1}

/-- The allowed digit multipliers on a representative. -/
@[expose]
noncomputable def letters (u : Word) : Finset (ZMod 5) :=
  if Prompt u then Finset.univ.erase 0 else {1}

/-- Number of centred rows accounted for. -/
@[expose]
noncomputable def mass (u : Word) : ℕ :=
  (if Free u then 9 else 1) * (if Prompt u then 4 else 1) * weight u

/-- The two multipliers, a shift and a reflection flag. -/
abbrev Coordinates := (ZMod 19 × ZMod 5) × ZMod 19 × Bool

/-- Coordinate choices used for this row. -/
@[expose]
noncomputable def seats (u : Word) : Finset Coordinates :=
  (clocks u ×ˢ letters u) ×ˢ Finset.univ ×ˢ directions u

/-- Place a representative in the indicated coordinates. -/
@[expose]
def seated (u : Word) (w : Coordinates) : Word := place u w.1.1 w.1.2 w.2.1 w.2.2

variable {u : Word} {w : Coordinates}

theorem Candidate.wide (h : Candidate u) : Wide u := h.both.wide h.good

theorem pieces (hw : w ∈ seats u) :
    w.1.1 ∈ clocks u ∧ w.1.2 ∈ letters u ∧ w.2.2 ∈ directions u := by
  simpa only [seats, Finset.mem_product, Finset.mem_univ, true_and, and_assoc] using hw

theorem clock_mem {a : ZMod 19} (ha : a ∈ clocks u) : a ∈ times := by
  rw [clocks] at ha
  split at ha
  · exact ha
  rw [Finset.mem_singleton] at ha
  rw [ha]
  decide +kernel

theorem letter_ne {b : ZMod 5} (hb : b ∈ letters u) : b ≠ 0 := by
  rw [letters] at hb
  split at hb
  · exact (Finset.mem_erase.mp hb).1
  rw [Finset.mem_singleton] at hb
  rw [hb]
  decide

theorem seat_nonzero (hw : w ∈ seats u) : w.1.1 ≠ 0 ∧ w.1.2 ≠ 0 :=
  ⟨time_ne _ (clock_mem (pieces hw).1), letter_ne (pieces hw).2.1⟩

theorem seat_card (u : Word) : (seats u).card = mass u * 19 := by
  have ht : (clocks u).card = if Free u then 9 else 1 := by
    unfold clocks
    split
    · decide +kernel
    rfl
  have hb : (letters u).card = if Prompt u then 4 else 1 := by
    unfold letters
    split
    · decide +kernel
    rfl
  have hd : (directions u).card = weight u := by
    by_cases h : zeroCode u < zeroCode (reverse u) <;> simp [directions, weight, h]
  rw [seats, Finset.card_product, Finset.card_product, Finset.card_product, ht, hb, hd,
    Finset.card_univ, ZMod.card, mass, Nat.mul_comm 19, Nat.mul_assoc _ (weight u)]

end ConductorDescent.Nineteen.Low
