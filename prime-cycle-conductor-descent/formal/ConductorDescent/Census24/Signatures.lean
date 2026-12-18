module

public import ConductorDescent.Census24.Tally

/-!
# Signatures for excluding a parent

Choose some compressed lags and digit differences, retaining
three bits at each. Every valid pair must match on these bits.
Coincidences on the same side are harmless in this test.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

open Nineteen.SignedKeys renaming value → number

open OddCatalog (rank rank_bound rank_high small small_eq)

/-- Lag and digit coordinates for each of the last two steps. -/
@[expose]
def tests (r : ℕ) : List (ℕ × ℕ) :=
  if r == 6 then
    [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
  else
    [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),
     (4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(6,1),(6,2)]

/-- Width of a signature. -/
@[expose]
def size (r : ℕ) : ℕ := 3*(tests r).length

/-- Coordinates contributing the indicated bit. -/
def point (r k : ℕ) := (tests r).getD (k/3) (0,0)

/-- Simultaneous signature bits of all the proposed rows. -/
@[expose]
def tag (ps : Batch) (b : Bank) (r k : ℕ) : ℕ :=
  small (fun j =>
    let t := (tests r).getD j (0,0)
    let u := tally (cells ps b r) r t.1 t.2 (2*r)
    select (side b) (inverse r (needed r t.1 t.2) u (k%3)) (read u (k%3))) (k/3)

/-- Agreement of multiplicity tables on every relevant entry. -/
@[expose]
def Agree (r : ℕ) (x y : Counts) : Prop :=
  ∀ j < 2*r, ∀ d < 5, x j d = y j d

/-- Integer representing the signature of row i. -/
@[expose]
def signature (ps : Batch) (b : Bank) (r i : ℕ) := number (tag ps b r) (size r) i

variable {r i j k s d : ℕ} {ps : Batch} {p : Node} {b : Bank} {x y : Counts}

theorem point_lt (hr : Late r) (hk : k < size r) :
    (point r k).1 < 2*r ∧ (point r k).2 < 5 := by
  have e : ∀ v : Fin (size r), (point r v.val).1 < 2*r ∧ (point r v.val).2 < 5 := by
    rcases hr with rfl | rfl <;> decide +kernel
  exact e ⟨k,hk⟩

theorem Agree.overlap_eq (h : Agree r x y) (hr : Late r) :
    overlap (2*r) x s d = overlap (2*r) y s d := by
  have hp := hr.step.pos
  refine sum_congr rfl fun j hj => sum_congr rfl fun t ht => ?_
  rw [h _ (mem_range.mp hj) _ (mem_range.mp ht),
    h _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by decide))]

theorem Written.tag_bit (hw : Written ps p b r i) (hr : Late r) (hi : i < capacity r)
    (hk : k < size r) :
    (tag ps b r k).testBit i =
      let t := point r k
      let z := overlap (2*r) (decoded p b r i) t.1 t.2
      (if (side b).testBit i then remainder (needed r t.1 t.2) z else z).testBit (k%3) := by
  obtain ⟨hs,hd⟩ := point_lt hr hk
  have he := hw.tally_ok hr hs hd
  have hm := Nat.mod_lt k (by decide : 0 < 3)
  dsimp only [point] at he ⊢
  rw [tag, small_eq, select_bit, he.inverse_bit hi hm, he.read_bit hm]
  split <;> rfl

theorem Written.same (hw : Written ps p b r i) (hv : Written ps p b r j) (hr : Late r)
    (hi : i < capacity r) (hj : j < capacity r) (hs : (side b).testBit i = (side b).testBit j)
    (ha : Agree r (decoded p b r i) (decoded p b r j)) :
    signature ps b r i = signature ps b r j := by
  apply eq_number
  intro k hk
  simp only [hw.tag_bit hr hi hk, hv.tag_bit hr hj hk, hs, ha.overlap_eq hr]

theorem Written.paired (hw : Written ps p b r i) (hv : Written ps p b r j) (hr : Late r)
    (hi : i < capacity r) (hj : j < capacity r)
    (hl : (side b).testBit i = false) (hu : (side b).testBit j = true)
    {P : Words} (hp : Valid P)
    (hx : Agree r (decoded p b r i) (actual (2*r) P.1))
    (hy : Agree r (decoded p b r j) (actual (2*r) P.2)) :
    signature ps b r i = signature ps b r j := by
  apply eq_number
  intro k hk
  obtain ⟨hs,hd⟩ := point_lt hr hk
  have he := remainder_sum (overlap_pool hr hp hs hd) (Nat.mod_lt k (by decide : 0 < 3))
  simp only [hw.tag_bit hr hi hk, hv.tag_bit hr hj hk, hl, hu, Bool.false_eq_true,
    ite_false, ite_true, hx.overlap_eq hr, hy.overlap_eq hr, he]

end Windows

end ConductorDescent.Census24
