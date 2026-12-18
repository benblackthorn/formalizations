module

public import ConductorDescent.Applications.PentagonReadback

/-!
# The layout of a refinement

In a parent with k time columns each child is specified by
its first k columns. The other k are the remainders. Every
multiplicity fits in three places, since completed multiplicities
are at most five. A row code also identifies its parent.
-/

public section

namespace ConductorDescent.Pentagon.Grid

open Binary


/-- Static parameters and the records retained at the preceding resolution. -/
structure Stage where
  /-- The alphabet has five letters for each of these q pentagon labels. -/
  q : ℕ
  /-- The number of parent time columns, doubled in each refinement. -/
  k : ℕ
  /-- The prime modulus for the four products at this resolution. -/
  p : ℕ
  /-- The time character sends one step to this residue and k steps to minus one. -/
  time : ℕ
  /-- The first four powers of this residue define the four digit characters. -/
  letter : ℕ
  /-- The number of bits reserved for each product modulo p. -/
  places : ℕ
  /-- The bit width of each of the two score histories in a parent record. -/
  past : ℕ
  /-- Whether to impose half-turn conjugation on the projected counts. -/
  turn : Bool
  /-- Packed records indexed by the parent address in each child code. -/
  parents : List ℕ

/-- Number of places for a parent index. -/
@[expose]
def address := 16

/-- Running sum in the given order. -/
@[expose]
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

/-- A multiplicity in the packed array. -/
@[expose]
def cell (x i : ℕ) := piece x (i*3) 3

/-- A record stores both earlier scores and the nonplain indicator. -/
@[expose]
def record (span past layout l r d : ℕ) :=
  layout + 2^span * (l + 2^past * (r + 2^past * d))

namespace Stage

variable (s : Stage)

/-- Number of full letters. -/
@[expose]
def alphabet := 5*s.q

/-- Number of parent cells. -/
@[expose]
def cells := s.k*s.alphabet

/-- Number of bits in the array of parent counts. -/
@[expose]
def span := s.cells*3

/-- Code width including the parent index. -/
@[expose]
def length := s.span+address

/-- Parent index in a code. -/
@[expose]
def index (x : ℕ) := piece x s.span address

/-- Parent record of a row. -/
@[expose]
def source (x : ℕ) := s.parents.getD (s.index x) 0

/-- Index of one parent cell. -/
@[expose]
def position (j d : ℕ) := j*s.alphabet+d

/-- The second k columns are the remainders. -/
@[expose]
def rest (x i : ℕ) := cell (s.source x) i - cell x i

/-- Packed second half of the new columns. -/
@[expose]
def other (x : ℕ) := pack 3 (s.rest x) s.cells

/-- Packed layout at twice the resolution. -/
@[expose]
def next (x : ℕ) := piece x 0 s.span + 2^s.span * s.other x

/-- Multiplicity in the first child of one parent column. -/
@[expose]
def count (x j d : ℕ) := cell x (s.position j d)

/-- Count of the projected letter in the first or second child. -/
@[expose]
def projection (x j d : ℕ) (second : Bool) :=
  total (fun a =>
    let i := s.position j (5*a+d)
    if second then s.rest x i else cell x i) s.q

/-- The two children are compared up to a simultaneous exchange. -/
structure Admits (x : ℕ) : Prop where
  small : x < 2^s.length
  listed : s.index x < s.parents.length
  within : ∀ i < s.cells, cell x i ≤ cell (s.source x) i
  size : ∀ j < s.k, total (s.count x j) s.alphabet = 12/s.k
  half : s.turn = true → ∀ j < s.k, ∀ d < 5, ∀ b,
    s.projection x j d b = s.projection x j ((5-d)%5) (b ^^ (s.k == 4))
  ordered : piece x 0 s.span ≤ s.other x

end Stage

end ConductorDescent.Pentagon.Grid
