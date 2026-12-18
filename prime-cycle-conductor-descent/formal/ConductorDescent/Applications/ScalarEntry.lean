module

public import ConductorDescent.Applications.PentagonWindow
public import ConductorDescent.Applications.PentagonReadback

/-!
# Individual entries in a scalar comparison

A record below capacity is admitted if its score is below the cutoff. The two sides of
a comparison occupy successive intervals of the record
numbers. Within one score the proposed entries must all
come from the same side or all be marked for retention.
-/

public section

namespace ConductorDescent.Pentagon.Scalar

/-- Number of possible records. The next bit marks a retained record. -/
@[expose]
def capacity := 33554432

/-- Radix of the 26-bit field containing the record and its mark. -/
@[expose]
def base := 67108864

/-- Reserved value of the score on invalid records. -/
@[expose]
def limit := 1099511627776

/-- The record lies before or after the side boundary. -/
@[expose]
def side (pivot r : ℕ) := if r < pivot then 0 else 1

/-- Scalar comparison with a common score for opposite sides. -/
@[expose]
def test (pivot : ℕ) (f : ℕ → ℕ) : Scan.Test where
  admits r := r < capacity ∧ f r < limit
  left := side pivot
  right r := 1 - side pivot r
  zone := f
  active _ := True
  emit r := r

/-- The two sides, and the third state indicating a retained record. -/
@[expose]
def state (pivot e : ℕ) := if e < capacity then side pivot e else 2

/-- Expose a natural index before performing a lookup. -/
@[expose]
def atIndex (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => f (n+1)

theorem atIndex_eq (f : ℕ → ℕ) (i : ℕ) : atIndex f i = f i := by cases i <;> rfl

/-- Read one entry from the words, each with 256 fields. -/
@[expose]
def entry (ws : List ℕ) (i : ℕ) :=
  Binary.piece (atIndex (fun j => ws.getD j 0) (i/256)) (26*(i%256)) 26

/-- The unmarked record of an entry. -/
@[expose]
def record (ws : List ℕ) (i : ℕ) := entry ws i % capacity

/-- The comparison key with the marked entry as the tie breaker. -/
@[expose]
def stamp (f : ℕ → ℕ) (ws : List ℕ) := atIndex fun i => f (record ws i)*base + entry ws i

theorem entry_lt (ws : List ℕ) (i : ℕ) : entry ws i < base := Binary.piece_lt _ _ _

theorem record_lt (ws : List ℕ) (i : ℕ) : record ws i < capacity :=
  Nat.mod_lt _ (by decide)

theorem stamp_eq (f : ℕ → ℕ) (ws : List ℕ) (i : ℕ) :
    stamp f ws i = f (record ws i)*base + entry ws i := atIndex_eq _ _

theorem stamp_score (f : ℕ → ℕ) (ws : List ℕ) (i : ℕ) :
    stamp f ws i / base = f (record ws i) := by
  rw [stamp_eq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (entry_lt ws i), Nat.zero_add]

theorem stamp_entry (f : ℕ → ℕ) (ws : List ℕ) (i : ℕ) :
    stamp f ws i % base = entry ws i := by
  rw [stamp_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (entry_lt ws i)]

end ConductorDescent.Pentagon.Scalar
