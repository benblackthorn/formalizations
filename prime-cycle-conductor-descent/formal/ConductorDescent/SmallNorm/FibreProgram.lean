module

public import ConductorDescent.SmallNorm.FibreRoutes
public import ConductorDescent.SmallNorm.FibreCyclic
public import ConductorDescent.SmallNorm.FibreDihedral

/-!
# The finite comparisons

Given the multiplication table, the number of cosets and a word,
the first lookup decides whether to perform a second comparison.
When requested, this comparison checks every partial matching
in the appropriate prefix.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

/-- Conjunction over an initial interval. -/
@[expose]
def allBefore (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i rest => rest && f i)

theorem allBefore_succ (f : ℕ → Bool) (n : ℕ) :
    allBefore f (n + 1) = (allBefore f n && f n) := rfl

theorem allBefore_get {f : ℕ → Bool} {n : ℕ} (h : allBefore f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBefore_succ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | less
    · exact h.2
    exact ih h.1 less

/-- Table selected by the action of the involution. -/
@[expose]
def useFilter (d : Bool) := if d then filterDihedral else filterCyclic

/-- Check the required comparisons on one side of the pair. -/
@[expose]
def accepts (s : Filter) (m p : ℕ) : Bool :=
  let k := principal (loops p)
  let b := marked s k
  firstTest s k && (role s k < 2 ||
    ((!b || 2 ≤ m) && allBefore (fun i => nextTest s k (cross (gather p (route b i))))
      (routeCount m b)))

/-- Evaluate a word. -/
@[expose]
def test (d : Bool) (m w : ℕ) := accepts (useFilter d) m (record d w)

/-- The initial symbol, coset count, histogram and two symmetry masks. -/
structure Pattern where
  /-- Symbol fixed at the first site of the word. -/
  head : ℕ
  /-- Number of occupied cosets in this projected inventory. -/
  groups : ℕ
  /-- Initial symbol multiplicities, with four bits per symbol. -/
  counts : ℕ
  /-- Bit mask of cosets whose first occurrence must use residue zero. -/
  rotate : ℕ
  /-- Bit mask of cosets that must begin after their identical predecessor. -/
  repeated : ℕ

/-- The three counts of a coset in one histogram. -/
@[expose]
def piece (r i : ℕ) : ℕ := (r >>> (12 * i)) % 4096

/-- The first occurrence of a freely oriented coset uses residue
zero. Among identical cosets start with the earlier one. -/
@[expose]
def step (p : Pattern) (r i : ℕ) : Bool :=
  let j := i / 3
  let new := fun g => piece p.counts g == piece r g
  Time.digit r i != 0 &&
    (i % 3 == 0 || !p.rotate.testBit j || !new j) &&
    (!p.repeated.testBit j || !new (j - 1))

/-- Allowed symbols at the current position. -/
@[expose]
def possible (p : Pattern) (r : ℕ) :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ).filter (step p r)

/-- Try the twelve symbols directly. A forbidden symbol imposes no
condition. Reduce the remaining histogram before the recursive call so
that prefixes with the same inventory share their admissibility tests. -/
@[expose]
def walk (p : Pattern) (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ w => f w) fun n visit r w =>
    dsimp% only [List.all_cons, List.all_nil, NatOps.add, NatOps.sub, NatOps.mul, NatOps.pow]
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ).all fun i =>
        !step p r i || NatOps.atIndex visit (r - 16 ^ i) (w + i * 16 ^ (9 - n))

theorem walk_succ (p : Pattern) (f : ℕ → Bool) (n r w : ℕ) :
    walk p f (n + 1) r w = (possible p r).all (fun i =>
      walk p f n (r - 16 ^ i) (w + i * 16 ^ (9 - n))) := by
  rw [possible, List.all_filter]
  simp only [walk, NatOps.atIndex_eq]
  rfl

/-- Check one inventory after fixing its first site. -/
@[expose]
def check (p : Pattern) (d : Bool) : Bool :=
  walk p (test d p.groups) 9 (p.counts - 16 ^ p.head) p.head

end ConductorDescent.SmallNorm.Time.Ten.Fibre
