module

public import ConductorDescent.Applications.OddOverlap
public import ConductorDescent.Applications.OddOrder

/-!
# Keys of dilated masks

Each of the fourteen overlap residues contributes four threshold
bits, starting at lag fourteen. These form the primary key.
The secondary parts are the sign and the twenty-nine membership
bits. The bit operations read the key of any dilate.
-/

public section

namespace ConductorDescent.OddCatalog

/-- A bit of the primary key. -/
@[expose]
def keyBit (S : Finset (ZMod 29)) (e : Bool) (n : ℕ) : Bool :=
  decide (n % 4 < residue S e (↑(14 - n / 4 : ℕ)))

/-- A bit of the key including its two tie breakers. -/
@[expose]
def address (S : Finset (ZMod 29)) (e : Bool) (n : ℕ) : Bool :=
  if n < 29 then decide ((n : ZMod 29) ∈ S) else if n = 29 then e else keyBit S e (n - 30)

/-- Primary key used to group possible matches. -/
@[expose]
def stamp (S : Finset (ZMod 29)) (e : Bool) : ℕ := rank (keyBit S e) 56

/-- Full key used for strict ordering. -/
@[expose]
def score (S : Finset (ZMod 29)) (e : Bool) : ℕ := rank (address S e) 86

/-- Simultaneous primary keys at the indicated multiplier and signs. -/
@[expose]
def key (d s n : ℕ) : ℕ :=
  plane ((d * (14 - n / 4)) % 29) (n % 4) s

/-- Simultaneous full keys including signs and membership. -/
@[expose]
def word (d s n : ℕ) : ℕ :=
  if n < 29 then entry ((d * n) % 29) else if n = 29 then s else key d s (n - 30)

variable {i d s : ℕ} {S T : Finset (ZMod 29)} {e f : Bool}

theorem stamp_mono (h : score S e ≤ score T f) : stamp S e ≤ stamp T f := by
  have hh (X : Finset (ZMod 29)) (b : Bool) (j : ℕ) :
      address X b (30 + j) = keyBit X b j := by
    rw [address, ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  have hx := rank_high (f := address S e) (g := address T f) (n := 30) (m := 56) h
  simpa only [hh, stamp] using hx

theorem key_bit (hi : i < width) (hd : (d : ZMod 29) ≠ 0) (s n : ℕ) :
    (key d s n).testBit i = keyBit (pull d 0 (sites i)) (s.testBit i) n := by
  rw [key, plane_bit hi (Nat.mod_lt _ (by decide)), keyBit, residue, residue, pull_lag hd]
  have he (k : ℕ) : (↑((d * k) % 29) : ZMod 29) = d * (k : ZMod 29) := by
    rw [← Nat.cast_mul, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
  rw [he]

theorem word_bit (hi : i < width) (hd : (d : ZMod 29) ≠ 0) (s n : ℕ) :
    (word d s n).testBit i = address (pull d 0 (sites i)) (s.testBit i) n := by
  rw [word, address]
  split
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, pull_mem, add_zero, at_site,
      ← Nat.cast_mul, ZMod.val_natCast]
  split
  · rfl
  exact key_bit hi hd _ _

theorem key_actual (hi : i < width) (n : ℕ) :
    (key 1 (entry 29) n).testBit i = keyBit (sites i) (sign i) n := by
  have h := key_bit (d := 1) hi (by decide) (entry 29) n
  rwa [Nat.cast_one, pull_id] at h

theorem word_actual (hi : i < width) (n : ℕ) :
    (word 1 (entry 29) n).testBit i = address (sites i) (sign i) n := by
  have h := word_bit (d := 1) hi (by decide) (entry 29) n
  rwa [Nat.cast_one, pull_id] at h

end ConductorDescent.OddCatalog
