module

public import ConductorDescent.Interval.ThirdStamp
public import ConductorDescent.Interval.ThirdBounds

/-!
# An index for matching the two lists of triples

A bit is set for each residue of a key. A missing bit
certifies absence. After this preliminary test the keys
are compared exactly.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Keep only rows allowed by the bound on their sum of squares. -/
@[expose]
def eligible (s : Bool) (p : Digits.Triple) : List Row :=
  if s then (options p).filter fun x => decide (energy x ≤ 87) else options p

/-- Both congruence keys and, where applicable, the energy test. -/
@[expose]
def index (s neg : Bool) (p : Digits.Triple) (x : Row) : ℕ :=
  if s then 151 * stamp neg p x + (if neg then 150 - energy x else energy x)
  else stamp neg p x

/-- Bit vector of all represented residues of the keys. -/
@[expose]
def flags (xs : List Row) (key : Row → ℕ) (m start : ℕ) : ℕ :=
  xs.foldl (fun v r => v ||| (1 <<< (key r % m))) start

/-- Keep every key represented on the other side and possibly extras. -/
@[expose]
def keep (xs ys : List Row) (k l : Row → ℕ) : List Row :=
  let a := flags ys l 16381 0
  let b := flags ys l 16384 0
  xs.filter fun x => a.testBit (k x % 16381) && b.testBit (k x % 16384)

private theorem set (xs : List Row) (k : Row → ℕ) (m i start : ℕ)
    (ok : start.testBit i = true ∨ ∃ x ∈ xs, i = k x % m) :
    (flags xs k m start).testBit i = true := by
  induction xs generalizing start with
  | nil =>
    simpa [flags] using ok
  | cons x xs ih =>
    apply ih
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
    rcases ok with h | ⟨y, hy, e⟩
    · exact .inl (.inl h)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl (.inr (by rw [e]; simp))
    exact .inr ⟨_, hy, e⟩

theorem kept {xs ys : List Row} {x y : Row} {k l : Row → ℕ}
    (hx : x ∈ xs) (hy : y ∈ ys) (eq : k x = l y) : x ∈ keep xs ys k l := by
  refine List.mem_filter.mpr ⟨hx, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact set ys l _ _ _ (.inr ⟨y, hy, by rw [eq]⟩)
  exact set ys l _ _ _ (.inr ⟨y, hy, by rw [eq]⟩)

variable {A B : Grid} {D E : Strip} {p : Shape}

theorem index_read (h : Diagram A B D E p) (v : Valid p.1) (w : Valid p.2) :
    index (simple p) false p.1 (read D p.1) =
      index (simple p) true p.2 (read E p.2) := by
  simp only [index, stamp_read h v w, Bool.false_eq_true, ite_false, ite_true]
  split
  next s =>
    have := energy_both h v w s
    omega
  rfl

end ConductorDescent.Interval.Third
