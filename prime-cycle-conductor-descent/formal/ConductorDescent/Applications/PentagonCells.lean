module

public import ConductorDescent.Applications.PentagonBasis
public import ConductorDescent.Applications.PentagonRanges
public import ConductorDescent.Applications.PentagonHalves

/-!
# Identifying the cells of one refinement

The record at the parent index supplies the combined counts.
Reading the first half from the low places then identifies
the second half by subtraction.
-/

public section

namespace ConductorDescent.Pentagon.Grid

/-- The count fields of a record display the given frame. -/
@[expose]
def Displays {q k : ℕ} (r : ℕ) (F : Frame q k) : Prop :=
  ∀ j < k, ∀ d < 5*q, cell r (j*(5*q)+d) = F j d

namespace Stage

/-- The parent and the first half are known. -/
structure Represents (s : Stage) (x : ℕ) (F : Frame s.q (2*s.k)) : Prop where
  combined : Displays (s.source x) (parent F)
  first : ∀ j < s.k, ∀ d < s.alphabet, s.count x j d = F j d

variable {s : Stage} {x j d : ℕ} {F : Frame s.q (2*s.k)}

theorem position_lt (hj : j < s.k) (hd : d < s.alphabet) :
    s.position j d < s.cells := by
  have he := Nat.mul_le_mul_right s.alphabet hj
  rw [Nat.succ_mul] at he
  rw [position, cells]
  omega

theorem Represents.both (h : s.Represents x F) (hj : j < s.k) (hd : d < s.alphabet) :
    cell (s.source x) (s.position j d) = F j d + F (j+s.k) d := by
  have hh := h.combined j hj d hd
  rw [parent, ZMod.val_natCast_of_lt hj] at hh
  exact hh

theorem Represents.last (h : s.Represents x F) (hj : j < s.k) (hd : d < s.alphabet) :
    s.rest x (s.position j d) = F (j+s.k) d := by
  have ht := h.first j hj d hd
  rw [count] at ht
  rw [rest, h.both hj hd, ht, Nat.add_sub_cancel_left]

private theorem value_neg {n a : ℕ} (ha : a < n) :
    (-(a : ZMod n)).val = (n-a)%n := by
  have he : -(a : ZMod n) = ((n-a : ℕ) : ZMod n) := by
    rw [Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]
  rw [he, ZMod.val_natCast]

theorem Basis.half_time (b : s.Basis) (h : Fin 4) : (b.probe h).time s.k = -1 := by
  rw [b.time_apply, ZMod.val_natCast_of_lt (by have := b.kpos; omega), b.turn]

theorem Basis.coefficient_eq (b : s.Basis) (h : Fin 4) (rev : Bool)
    (hj : j < s.k) (hd : d < s.alphabet) :
    (s.coefficient h.val rev (s.position j d) : ZMod s.p) = atCell (b.probe h) rev j d := by
  have hp : 0 < s.alphabet := Nat.zero_lt_of_lt hd
  have ht : j < 2*s.k := by omega
  dsimp only [coefficient, position]
  rw [Nat.mul_comm j s.alphabet, Nat.mul_add_div hp, Nat.div_eq_of_lt hd, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hd, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow]
  have hd' : d < 5*s.q := hd
  cases rev
  · simp only [atCell, Bool.false_eq_true, ite_false, Probe.weight, b.time_apply,
      b.letter_apply, ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt hd', exponent]
  simp only [atCell, ite_true, Probe.weight, b.time_apply, b.letter_apply,
    value_neg ht, value_neg hd', exponent, alphabet]

end Stage

end ConductorDescent.Pentagon.Grid
