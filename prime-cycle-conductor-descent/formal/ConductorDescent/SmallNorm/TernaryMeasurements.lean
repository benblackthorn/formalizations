module

public import ConductorDescent.SmallNorm.TernaryMatrix
public import ConductorDescent.SmallNorm.TernaryRaw

/-!
# Recovering all three comparison values

The first value uses the same matrix at every setting. Compute
it before selecting the fifth-root exponents. The two additional
values use only the exponents at a single setting.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Ten.Fibre

universe u

variable {G : Type u} [Group G] [Fintype G] {A : G → ℂ} {r : ℕ}

/-- Cubic invariant of the packed lag sums for each setting and comparison. -/
@[expose]
def observe (n a b c d e f g h i : ℕ) : ℕ → ℕ → ℕ := fun k m =>
  checksum (encode (raw10 (pairTerm (matrix n k m)) 0 1 a b c d e f g h i) (alpha m 0))

/-- Constant character invariant evaluated at setting zero. -/
@[expose]
def primary (o : ℕ → ℕ → ℕ) := o 0 0

/-- Square of the quadratic character invariant reduced modulo 2¹⁴⁰ − 1. -/
@[expose]
def secondary (o : ℕ → ℕ → ℕ) (k : ℕ) := o k 1 ^ 2 % modulus

/-- Sum of the four directional invariants reduced modulo 2¹⁴⁰ − 1. -/
@[expose]
def tertiary (o : ℕ → ℕ → ℕ) (k : ℕ) := (o k 2 + o k 3 + o k 4 + o k 5) % modulus

/-- All three computed values agree with the corresponding residues of a stamp. -/
structure Reads (o : ℕ → ℕ → ℕ) (k : ℕ) (s : Stamp) : Prop where
  first : primary o = s.initial.val
  second : secondary o k = s.middle.val
  third : tertiary o k = s.last.val

/-- Invariants computed from the template and occurrence order of a candidate. -/
@[expose]
def Candidate.measure (c : Candidate A) : ℕ → ℕ → ℕ :=
  observe c.n (c.p 2).val (c.p 3).val (c.p 4).val (c.p 5).val (c.p 6).val
    (c.p 7).val (c.p 8).val (c.p 9).val (c.p 10).val

theorem Candidate.observe_eq (c : Candidate A) (hr : r ≠ 0) (row : IsRow r A) (m : ℕ) :
    c.measure c.ticket m =
      (invariant (fun i => weighted A (c.e (lag i)) c.z c.w m)).val := by
  have eq := raw_eq (matrix c.n c.ticket m) c.p
  rw [c.zero, c.one, Fin.val_zero, Fin.val_one] at eq
  rw [Candidate.measure, observe, ← eq, c.packed hr row]
  exact checksum_eq _

theorem Candidate.reads (c : Candidate A) (hr : r ≠ 0) (row : IsRow r A) :
    Reads c.measure c.ticket (stamp A c.e c.z c.w) := by
  constructor
  · have eq := raw_eq (matrix c.n 0 0) c.p
    rw [c.zero, c.one, Fin.val_zero, Fin.val_one] at eq
    have pe := c.packed hr row 0
    rw [matrix_first c.n c.ticket] at pe
    rw [primary, Candidate.measure, observe, ← eq, pe,
      show (fun j => digit (weighted A (c.e (lag j)) c.z c.w 0)) =
        digit ∘ pulse A c.e c.z c.w by funext j; simp [pulse, weighted_main], checksum_eq]
    rfl
  · rw [secondary, c.observe_eq hr row]
    simp only [weighted_quadratic, stamp, record]
    rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl
  have value (j : ℕ) (lo : 0 < j) (hi : j < 5) :
      c.measure c.ticket (j + 1) = (invariant (single A c.e (c.z ^ j) c.w)).val := by
    rw [c.observe_eq hr row]
    simp only [weighted_single _ _ _ _ lo hi]
    rfl
  rw [tertiary, value 1 (by decide) (by decide), value 2 (by decide) (by decide),
    value 3 (by decide) (by decide), value 4 (by decide) (by decide), pow_one, ← ZMod.val_natCast]
  simp only [Nat.cast_add, ZMod.natCast_zmod_val, stamp, record]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
