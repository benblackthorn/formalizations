module

public import ConductorDescent.Applications.NativeCovariance
public import ConductorDescent.Applications.OddOrder
import Mathlib.Data.Finset.Prod

/-!
# Normalized words and their multiplicities

Use the first moment to distinguish the choices of time and digit
multiplier. Once the first moment has been normalized, retain the
smaller of the two zero masks in binary order. It gets an extra
copy precisely when the masks are distinct.
-/

public section

namespace ConductorDescent.Nineteen

/-- The allowed slopes, including zero for the two coordinate axes. -/
@[expose]
def Slope (y : ZMod 19) : Prop :=
  y.val ∈ ([0, 1, 2, 3, 4, 5, 7, 10, 11, 13] : List ℕ)

/-- Representatives for the first two moment entries. -/
@[expose]
def Level (x y : ZMod 19) : Prop := x = 0 ∧ y = 0 ∨ x = 1 ∧ Slope y

/-- The binary code of the positions of digit zero. -/
@[expose]
def zeroCode (u : Word) : ℕ :=
  OddCatalog.rank (fun i => decide (u i = 0)) 19

/-- A representative eligible for the count. -/
@[expose]
def Canonical (u : Word) : Prop :=
  Flat u ∧ centre u 0 = 0 ∧ zeroCode u ≤ zeroCode (reverse u) ∧
    Level (moment u 1 1) (moment u 1 2)

/-- The time and alphabet changes allowed at this level. -/
@[expose]
noncomputable def multipliers (x : ZMod 19) : Finset (ZMod 19 × Bool) :=
  letI : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then {(1, false)} else (Finset.univ.erase 0) ×ˢ Finset.univ

/-- Number of multiplier choices. -/
@[expose]
def scale (x : ZMod 19) : ℕ := if x = 0 then 1 else 36

/-- Reflection choices on a single representative. -/
@[expose]
def directions (u : Word) : Finset Bool :=
  if zeroCode u < zeroCode (reverse u) then Finset.univ else {false}

/-- A representative accounts for both directions when the masks differ. -/
@[expose]
def weight (u : Word) : ℕ :=
  1 + (decide (zeroCode u < zeroCode (reverse u))).toNat

/-- All centred words accounted for by one normalized word. -/
@[expose]
def mass (u : Word) : ℕ := scale (moment u 1 1) * weight u

/-- A multiplier pair, a time shift and an optional reflection. -/
abbrev Coordinates := (ZMod 19 × Bool) × ZMod 19 × Bool

/-- All coordinate choices for this representative. -/
@[expose]
noncomputable def seats (u : Word) : Finset Coordinates :=
  multipliers (moment u 1 1) ×ˢ Finset.univ ×ˢ directions u

/-- The word determined by a representative and its coordinates. -/
@[expose]
def seated (u : Word) (w : Coordinates) : Word := place u w.1.1 w.2.1 w.1.2 w.2.2

theorem mult_ne {x a : ZMod 19} {b : Bool} (h : (a, b) ∈ multipliers x) : a ≠ 0 := by
  simp only [multipliers] at h
  split at h
  · simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]
    decide
  exact (Finset.mem_erase.mp (Finset.mem_product.mp h).1).1

theorem dir_lt {u : Word} (h : true ∈ directions u) :
    zeroCode u < zeroCode (reverse u) := by
  rw [directions] at h
  split at h
  · assumption
  simp at h

theorem seat_labels {u : Word} {w : Coordinates} (hw : w ∈ seats u) :
    w.1 ∈ multipliers (moment u 1 1) ∧ w.2.2 ∈ directions u := by
  simpa only [seats, Finset.mem_product, Finset.mem_univ, true_and] using hw

theorem seat_ne {u : Word} {w : Coordinates} (hw : w ∈ seats u) : w.1.1 ≠ 0 :=
  mult_ne (x := moment u 1 1) (a := w.1.1) (b := w.1.2) (seat_labels hw).1

theorem seats_card (u : Word) : (seats u).card = mass u * 19 := by
  have hm (x) : (multipliers x).card = scale x := by
    unfold multipliers scale
    split
    · simp
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    decide
  have hw : (directions u).card = weight u := by
    by_cases h : zeroCode u < zeroCode (reverse u) <;> simp [directions, weight, h]
  rw [seats, Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card, hm, hw,
    mass, Nat.mul_comm 19, Nat.mul_assoc]

end ConductorDescent.Nineteen
