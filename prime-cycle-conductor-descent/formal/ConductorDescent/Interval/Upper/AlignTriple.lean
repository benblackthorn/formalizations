module

public import ConductorDescent.Interval.Upper.LagCounts
public import ConductorDescent.Interval.Upper.FourDirections
public import ConductorDescent.Interval.Upper.IndexTriple

/-!
# Equal labels on the two ends of every mixed edge
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

private theorem combined {q r : ℕ} (l : Uniform k q X) (s : Uniform k r Y) :
    LengthCycles k (fun j => j = q ∨ j = r) (X + Y) := by
  induction l with
  | nil =>
    rw [zero_add]
    induction s with
    | nil => exact .nil
    | cons i a ip id ha eq _ ih => exact .cons i a ip id ha (.inr eq) ih
  | cons i a ip id ha eq _ ih =>
    rw [add_assoc]
    exact .cons i a ip id ha (.inl eq) ih

variable [Group G]

theorem Counts.both (h : Counts k j A B) (t : G) (ne : t ≠ 1) :
    LengthCycles k (fun i => i = 11 ∨ i = 13) (rowBag (correctedList A B t)) := by
  obtain ⟨S, T, eq, l, r, _⟩ := h t ne
  rw [eq]
  exact combined l r

theorem line_bounds {a c : Fin 4 → ℂ} {e f : Fin 4 → ℕ}
    (na : ∀ i, a i ≠ 0) (nc : ∀ i, c i ≠ 0) (low : 10 ≤ X.card) (high : 12 ≤ Y.card) :
    LineBounds 143 11 13 e a f c X Y := by
  intro z good
  have l := four_directions (m := 143) a na good
  have t := four_directions (m := 143) c nc good
  have limits (q : ℕ) : allowance 143 e a q z + allowance 143 f c q z ≤ 8 :=
    Nat.add_le_add (allowance_le.trans l) (allowance_le.trans t)
  have lines_le (q : ℕ) : (lines 143 e a q z ∪ lines 143 f c q z).card ≤ 8 :=
    (card_union_le _ _).trans (Nat.add_le_add (lines_bound.trans l) (lines_bound.trans t))
  exact ⟨(limits 11).trans_lt (by decide), (limits 13).trans_lt (by decide),
    (lines_le 11).trans_lt (by omega), (lines_le 13).trans_lt (by omega)⟩

theorem mixed_equal (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (left : w.TwoPrimes) (right : v.TwoPrimes) (h : Counts k j A B)
    {i l : Fin 3} (f : w.width i = 11) (g : w.width l = 13) : w.tag i = w.tag l := by
  obtain ⟨U⟩ := w.index b.hk.ne_zero left
  obtain ⟨V⟩ := v.index b.hk.ne_zero right
  have a := w.partial_block b.hk.ne_zero i
  have c := w.partial_block b.hk.ne_zero l
  rw [f] at a
  rw [g] at c
  obtain ⟨_, _, hi, _, si⟩ := w.facts i
  obtain ⟨_, _, hl, _, sl⟩ := w.facts l
  exact mixed_rectangle b.odd.pos (by have := b.least; omega)
    (by decide : Nat.Prime 11) (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
    pair.1 pair.2.1 U V h.both hi hl a c (.inl ⟨w.part_le i, w.part_le l⟩)
    (line_bounds U.nz V.nz (by omega) (by omega))

end ConductorDescent.Interval.Upper
