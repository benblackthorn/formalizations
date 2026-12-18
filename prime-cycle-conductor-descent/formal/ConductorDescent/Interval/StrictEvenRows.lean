module

public import ConductorDescent.Interval.StrictAdjustment
public import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.Interval.StrictPossibilities

/-!
# The adjusted partitions at even orders

With least prime seven and even order at most twenty-six, an adjusted row
has one prime cycle or three. In the latter case two have length seven
and the third has length seven, eleven or thirteen.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}

/-- A single prime cycle after sign adjustment. -/
structure Single (k q : ℕ) (A : G → ℂ) : Prop where
  prime : q.Prime
  divides : q ∣ k
  form : ∃ a ∈ roots k, Adjusted A (cycleBag q a)

/-- Two sevens and one more prime cycle after sign adjustment. -/
structure Triple (k q : ℕ) (A : G → ℂ) : Prop where
  prime : q.Prime
  choices : q = 7 ∨ q = 11 ∨ q = 13
  form : ∃ X, Adjusted A X ∧ SmallNorm.Three k 7 7 q X

theorem three_size {X} (h : SmallNorm.Three k 7 7 q X) : X.card = 14 + q := by
  obtain ⟨_, a, _, Y, parts, rfl⟩ := h
  rw [Multiset.card_add, card_cycleBag, two_size parts]
  omega

theorem Single.length (h : Single k q A) :
    q = Fintype.card G + 1 ∨ q + 1 = Fintype.card G := by
  obtain ⟨a, _, adj⟩ := h.form
  simpa only [card_cycleBag] using adj.size

theorem Triple.length (h : Triple k q A) :
    14 + q = Fintype.card G + 1 ∨ 15 + q = Fintype.card G := by
  obtain ⟨X, adj, parts⟩ := h.form
  have := adj.size
  have := three_size parts
  omega

theorem even_rows (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 26) (even : Even (Fintype.card G))
    (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    (∃ q, Single k q A) ∨ ∃ q, Triple k q A := by
  obtain ⟨X, adj, cyc⟩ := adjusted ko least hi row sign
  obtain ⟨i, size⟩ := even
  have := adj.size
  have odd : Odd X.card := ⟨X.card / 2, by omega⟩
  have small : X.card < 4 * 7 := by omega
  have gap (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 7) : X.card < 3 * r := by
    have := (next least rp rd).resolve_left ne
    omega
  rcases SmallNorm.odd_partition ko least (by decide) cyc odd small gap with
      ⟨p, d, a, ha, eq⟩ | ⟨r, s, rp, sp, lo, sort, total, parts⟩
  · exact .inl ⟨X.card, p, d, a, ha, eq ▸ adj⟩
  have := primes rp lo (by omega)
  have := primes sp (by omega) (by omega)
  obtain rfl : r = 7 := by omega
  exact .inr ⟨s, sp, by omega, X, adj, parts⟩

end ConductorDescent.Interval.Strict
