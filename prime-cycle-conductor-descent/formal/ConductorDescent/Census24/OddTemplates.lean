module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Census24.OddRows

/-!
# Template pairs for the surviving palettes

Each template pairs two lists of signed indices.
Precompute two masks per oriented row. An absent magnitude on
one side must occur at least twice on the other. This test uses
only the number of magnitudes, so the same templates serve all
odd primes.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- Positions in the palette represented fewer than s times in one row. -/
@[expose]
def scarce (b s : ℕ) (l : List ℕ) :=
  positions ((List.range b).filter fun i => Nat.blt ((l.map unsigned).count (i+1)) s)

/-- An oriented row of indices with its weight and both masks. -/
abbrev Shape := List ℕ × ℕ × ℕ × ℕ

/-- The auxiliary information for pairing this row. -/
@[expose]
def shape (b : ℕ) (l : List ℕ) : Shape :=
  (l,tag l,scarce b 1 l,scarce b 2 l)

/-- Test the order under exchange and both occurrence restrictions. -/
@[expose]
def combine (x y : Shape) : Bool :=
  Nat.ble x.2.1 y.2.1 && Nat.beq (x.2.2.1 &&& y.2.2.2) 0 &&
    Nat.beq (x.2.2.2 &&& y.2.2.1) 0

/-- The universal possibilities for b distinct magnitudes. -/
@[expose]
def templates (b : ℕ) : List Template :=
  let rs := (rows b).map (shape b)
  rs.flatMap fun x => rs.flatMap fun y => if combine x y then [(x.1,y.1)] else []

private theorem clear {b u v : ℕ} {x y : List ℕ} (hu : u+v = 3)
    (h : ∀ i < b, 2 ≤ ((x++y).map unsigned).count (i+1)) :
    (scarce b u x &&& scarce b v y) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_contra hh
  simp only [scarce, Bool.not_eq_false, Bool.and_eq_true, positions_bit,
    List.mem_filter, List.mem_range, Nat.blt_eq] at hh
  have ht := h i hh.1.1
  rw [List.map_append, List.count_append] at ht
  omega

theorem mem_templates {b : ℕ} {x y : List ℕ} (hx : x ∈ rows b) (hy : y ∈ rows b)
    (ho : tag x ≤ tag y) (h : ∀ i < b, 2 ≤ ((x++y).map unsigned).count (i+1)) :
    (x,y) ∈ templates b := by
  have he : combine (shape b x) (shape b y) = true := by
    simp only [combine, shape, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    exact ⟨⟨ho,clear (by decide) h⟩,clear (by decide) h⟩
  exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hx,List.mem_flatMap.mpr
    ⟨_,List.mem_map_of_mem hy,by rw [ite_eq_left he]; simp [shape]⟩⟩

end ConductorDescent.Census24.OddLabels
