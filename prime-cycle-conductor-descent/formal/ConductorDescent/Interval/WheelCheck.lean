module

public import ConductorDescent.Interval.MomentOrbits
public import ConductorDescent.Interval.ThirdTables

/-!
# The three nonzero grades 1, 2 and 4

The second moments in each grade are added after matching
opposite first moments. From grades one and two the first
equation determines a common ratio and the next one
determines the unknown first moment in grade four.
-/

public section

namespace ConductorDescent.Interval.Wheel

universe u v

open Finset Digits Triad Moment

/-- Two copies of the same grade row. -/
@[expose]
def shape : Shape := ((1,2,4),(1,2,4))

/-- First moment in the first row and sum of the second moments. -/
@[expose]
def coupled (s t : Nine.Triple) : List Data :=
  (choices false s).flatMap fun x =>
    ((choices false t).filter fun y => decide (x.1 + y.1 = 0)).map fun y => (x.1,x.2+y.2)

/-- The three equations before using the logarithm table. -/
@[expose]
def Laws (x y z : Data) (r : K) : Prop :=
  x.1 * r = x.2 + y.1 * bar x.1 ∧
  y.1 * r = y.2 + z.1 * bar y.1 ∧
  z.1 * r = z.2 + chi (-1) * (x.1 * bar z.1)

/-- The equations for the first two grades force a failure at the last. -/
@[expose]
noncomputable def fails (t : ℕ) (x y : Data) : Bool :=
  let r := (x.2 + y.1 * bar x.1) * x.1⁻¹
  let z := (y.1 * r - y.2) * (bar y.1)⁻¹
  !present t z || decide (z * r ≠ lookup t z + chi (-1) * (x.1 * bar z))

/-- A verified exclusion for the three lists of candidate moments. -/
@[expose]
noncomputable def empty (u v w : List Data) : Bool :=
  let t := index w
  let u := reps u
  let s := index v
  let b := readout s
  covers s v && covers t w &&
  u.all (fun x => decide (x.1 ≠ 0)) &&
  b.all (fun y => decide (bar y.1 ≠ 0)) &&
  u.all (fun x => b.all (fun y => fails t x y))

/-- Apply the test to the three columns read on the quotient. -/
@[expose]
noncomputable def test (s t : Third.Row) : Bool :=
  empty (coupled s.2.1 t.2.1) (coupled s.2.2.1 t.2.2.1) (coupled s.2.2.2 t.2.2.2)

private theorem move {x y : Data} {c r : K} {i j : Fin 7} (e : j - i = i)
    (h : x.1 * r = x.2 + c * (y.1 * bar x.1)) :
    (shift i x).1 * r = (shift i x).2 + c * ((shift j y).1 * bar (shift i x).1) := by
  simp only [shift, map_mul]
  rw [mul_assoc, h]
  have a := chi_sub j i
  rw [e] at a
  calc
    _ = chi i * x.2 + c * ((chi i) * (y.1 * bar x.1)) := by ring
    _ = _ := by
      conv_lhs => rhs; rhs; lhs; rw [a]
      ring

private theorem moves {x y z : Data} {r : K} (h : Laws x y z r) (i : Fin 7) :
    Laws (shift i x) (shift (i+i) y) (shift ((i+i)+(i+i)) z) r := by
  have a := move (x := x) (y := y) (c := 1) (r := r) (add_sub_cancel_left i i)
    (by rw [one_mul]; exact h.1)
  have b := move (x := y) (y := z) (c := 1) (r := r) (add_sub_cancel_left (i+i) (i+i))
    (by rw [one_mul]; exact h.2.1)
  rw [one_mul] at a b
  exact ⟨a,b,move (by exact
    (by decide : ∀ j : Fin 7, j - ((j+j)+(j+j)) = ((j+j)+(j+j))) i) h.2.2⟩

theorem inconsistent {u v w : List Data} {x y z : Data} {r : K} (h : empty u v w = true)
    (hx : x ∈ u) (hy : y ∈ v) (hz : z ∈ w) (l : Laws x y z r) : False := by
  let i := offset x
  have leftMem := representative hx
  have laws := moves l i
  simp only [empty, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨sv,tw⟩, left⟩, right⟩, bad⟩ := h
  have m := readout_mem (covered sv hy (i+i))
  obtain ⟨yes, val⟩ := covered tw hz ((i+i)+(i+i))
  let x := shift i x
  let y := shift (i+i) y
  let z := shift ((i+i)+(i+i)) z
  have a := of_decide_eq_true (List.all_eq_true.mp left _ leftMem)
  have b := of_decide_eq_true (List.all_eq_true.mp right _ m)
  have eq := List.all_eq_true.mp (List.all_eq_true.mp bad _ leftMem) _ m
  have er : (x.2 + y.1 * bar x.1) * x.1⁻¹ = r := by
    rw [← laws.1, mul_comm x.1, mul_assoc, Triad.mul_inv a, mul_one]
  have ez : (y.1 * r - y.2) * (bar y.1)⁻¹ = z.1 := by
    rw [laws.2.1, add_sub_cancel_left, mul_assoc, Triad.mul_inv b, mul_one]
  change fails (index w) x y = true at eq
  change present (index w) z.1 = true at yes
  change lookup (index w) z.1 = z.2 at val
  simp only [fails, er, ez, yes, Bool.not_true, Bool.false_or, val, decide_eq_true_eq] at eq
  exact eq laws.2.2

end ConductorDescent.Interval.Wheel
