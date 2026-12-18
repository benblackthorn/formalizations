module

public import ConductorDescent.Applications.CirclePacked
public import ConductorDescent.Applications.ArcKey

/-!
# Checking the order of the reports

Read either signed key directly on an individual code, using
the same low residues as the comparison of the full banks.
-/

public section

namespace ConductorDescent.Pentagon.Circle

open Grid Binary


/-- The correction at zero is written as four modulo sixteen. -/
@[expose]
def tune (x : ℕ) (d : Digit 5) :=
  2 * piece (circular x) (d.val*12) 12 + cell x d.val + cell x ((25-d.val)%25) +
    if d.val = 0 then 4 else 0

/-- The j-th difference with the indicated orientation. -/
@[expose]
def part (x : ℕ) (b : Bool) (j : ℕ) :=
  let a := tune x (Parity.start j) % 16
  let c := tune x (Parity.stop j) % 16
  if b then (16+c-a)%16 else (16+a-c)%16

/-- Individual parity key. -/
@[expose]
def code (x : ℕ) (b : Bool) := pack 4 (part x b) 12

theorem tuned (x : ℕ) (d : Digit 5) :
    (tune x d : ℤ) = Parity.tone (Parity.read x) d + 16*mark d := by
  rw [tune, Parity.tone, ← read_circular, initial, initial x (-d), reflected]
  by_cases h : d = 0
  · simp only [h, ZMod.val_zero, mark, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  simp [mark, h]

theorem part_eq (x : ℕ) (b : Bool) (j : ℕ) :
    part x b j =
      Parity.residue (if b then -Parity.sample (Parity.read x) j else
        Parity.sample (Parity.read x) j) := by
  have ha := tuned x (Parity.start j)
  have hc := tuned x (Parity.stop j)
  unfold part Parity.residue Parity.sample
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem code_eq (x : ℕ) (b : Bool) : code x b = Parity.key (Parity.read x) b :=
  pack_congr fun j _ => part_eq x b j

end ConductorDescent.Pentagon.Circle
