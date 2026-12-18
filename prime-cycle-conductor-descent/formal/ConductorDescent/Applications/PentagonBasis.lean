module

public import ConductorDescent.Applications.PentagonHistory
public import ConductorDescent.Applications.PentagonSample
import Mathlib.Tactic.Ring

/-!
# The four character pairs used in a stage

The time base has its k-th power equal to minus one.
The first four powers of the alphabet base all vary within
a fixed pentagon. These are the only root checks needed.
-/

public section

namespace ConductorDescent.Pentagon.Grid

namespace Stage

/-- Conditions on a stage, checked independently of its data. -/
structure Basis (s : Stage) : Prop where
  positive : 0 < s.q
  resolution : s.k = 1 ∨ s.k = 2 ∨ s.k = 4
  prime : s.p.Prime
  large : 50 < s.p
  fits : s.p ≤ 2^s.places
  time_ne : (s.time : ZMod s.p) ≠ 1
  turn : (s.time : ZMod s.p)^s.k = -1
  root : (s.letter : ZMod s.p)^s.alphabet = 1
  moving : ∀ h : Fin 4, ((s.letter : ZMod s.p)^(h.val+1))^s.q ≠ 1

variable {s : Stage}

theorem Basis.kpos (b : s.Basis) : 0 < s.k := by
  have h := b.resolution
  omega

theorem Basis.places (b : s.Basis) : 0 < s.places := by
  have h := b.large
  have ht := b.fits
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, pow_zero] at ht
  omega

theorem Basis.ppos (b : s.Basis) : 0 < s.p := b.prime.pos

theorem cyclic_powers {p n : ℕ} [NeZero n] {z : ZMod p} (hz : z^n = 1)
    (x y : ZMod n) : z^(x+y).val = z^x.val * z^y.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]

theorem Basis.period (b : s.Basis) : (s.time : ZMod s.p)^(2*s.k) = 1 := by
  rw [Nat.mul_comm, pow_mul, b.turn]
  ring

/-- Characters for the h-th sampled frequency. -/
@[expose]
def Basis.probe (b : s.Basis) (h : Fin 4) : Probe s.p s.q (2*s.k) := by
  letI : NeZero s.q := ⟨b.positive.ne'⟩
  letI : NeZero s.k := ⟨b.kpos.ne'⟩
  let z := (s.letter : ZMod s.p)^(h.val+1)
  have hz : z^(5*s.q) = 1 := by
    unfold z
    rw [pow_right_comm, show (s.letter : ZMod s.p)^(5*s.q) = 1 from b.root, one_pow]
  refine {
    time := fun j => (s.time : ZMod s.p)^j.val
    letter := fun d => z^d.val
    time_zero := by rw [ZMod.val_zero, pow_zero]
    letter_zero := by rw [ZMod.val_zero, pow_zero]
    time_add := cyclic_powers b.period
    letter_add := cyclic_powers hz
    time_moves := ?_
    letter_moves := ?_ }
  · refine ⟨(↑(1 : ℕ) : ZMod (2*s.k)), ?_⟩
    rw [ZMod.val_natCast_of_lt (by have := b.kpos; omega), pow_one]
    exact b.time_ne
  refine ⟨(↑s.q : Digit s.q), ?_, ?_⟩
  · rw [← Nat.cast_ofNat (R := Digit s.q) (n := 5), ← Nat.cast_mul, ZMod.natCast_self]
  rw [ZMod.val_natCast_of_lt (by have := b.positive; omega)]
  exact b.moving h

theorem Basis.time_apply (b : s.Basis) (h : Fin 4) (j : ZMod (2*s.k)) :
    (b.probe h).time j = (s.time : ZMod s.p)^j.val := by rfl

theorem Basis.letter_apply (b : s.Basis) (h : Fin 4) (d : Digit s.q) :
    (b.probe h).letter d = (s.letter : ZMod s.p)^((h.val+1)*d.val) :=
  (pow_mul _ _ _).symm

end Stage

end ConductorDescent.Pentagon.Grid
