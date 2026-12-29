module

public import BHT10PrimeBoard

public section

/- Explicit recovery over ℚ on the physical bit-key carrier. -/
noncomputable section

namespace BHT10.Rational

open Fourier

/-- One rational column and the remaining first-row increments of an additive array. -/
abbrev Edge (p : ℕ) := (ZMod p → ℚ) × ({j : ZMod p // j ≠ 0} → ℚ)

/-- Two rational sum-array margins and the common difference profile with its offset. -/
abbrev Payload (p : ℕ) := (Edge p × Edge p) × Knob p

variable {p : ℕ}

/-- Extract a rational array's zero column and the increments along its zero row. -/
@[expose] def edge (A : SheetQ p) : Edge p :=
  (fun a => A a 0, fun j => A 0 j.val - A 0 0)

/-- Extend the increments by zero at the distinguished column. -/
def fringe (w : Edge p) (j : ZMod p) : ℚ := if h : j = 0 then 0 else w.2 ⟨j,h⟩

/-- Add the column increments to each prescribed zero-column entry. -/
def panel (w : Edge p) : SheetQ p := fun a j => w.1 a + fringe w j

theorem panel_ok (w : Edge p) : stripQ (panel w) := by
  intro a j
  simp [panel, fringe]

theorem edge_panel (w : Edge p) : edge (panel w) = w := by
  apply Prod.ext
  · funext a
    simp [edge, panel, fringe]
  · funext j
    simp [edge, panel, fringe, j.property]

theorem panel_edge {A : SheetQ p} (h : stripQ A) : panel (edge A) = A := by
  funext a j
  by_cases e : j = 0
  · subst j
    simp [panel, edge, fringe]
  · simpa only [panel, edge, fringe, dite_eq_right e] using (h a j).symm

/-- Select the upper or lower rational sum-array data. -/
def selectEdge (v : Payload p) (s : Bool) : Edge p := if s then v.1.2 else v.1.1

variable [Fact p.Prime]

/-- Read the two sum margins and the common difference data from a rational velocity matrix. -/
@[expose] def readBoard (X : Board p) : Payload p :=
  ((edge (plusQ X false), edge (plusQ X true)), knob (minusQ X false))

/-- Recover the two column blocks by halving each reindexed sum plus or minus its difference. -/
def assemble (v : Payload p) : Board p := Matrix.of fun i c =>
  let sum := panel (selectEdge v i.1) i.2 (key i.1 c.2)
  let dif := fill v.2 i.2 c.2
  if c.1 then (sum - dif)/2 else (sum + dif)/2

theorem plus_assemble (v : Payload p) (s : Bool) :
    plusQ (assemble v) s = panel (selectEdge v s) := by
  funext a j
  simp [plusQ, assemble, key_twice]; ring

theorem minus_assemble (v : Payload p) (s : Bool) : minusQ (assemble v) s = fill v.2 := by
  funext a j
  simp [minusQ, assemble]; ring

theorem member (v : Payload p) : assemble v ∈ physical p := by
  apply (physical_iff _).mpr
  constructor
  · intro s
    rw [plus_assemble]
    exact panel_ok _
  · rw [minus_assemble, minus_assemble]
    exact fill_ready _

theorem parse_assemble (v : Payload p) : readBoard (assemble v) = v := by
  simp [readBoard, plus_assemble, minus_assemble, edge_panel, knob_fill, selectEdge]

theorem assemble_parse (hp : 5 ≤ p) (X : Board p) (h : X ∈ physical p) :
    assemble (readBoard X) = X := by
  obtain ⟨hs, hd⟩ := (physical_iff X).mp h
  obtain ⟨l, r⟩ := fill_knob hp hd
  have e (s : Bool) : panel (selectEdge (readBoard X) s) = plusQ X s := by
    cases s
    · exact panel_edge (hs false)
    · exact panel_edge (hs true)
  have f (s : Bool) : fill (readBoard X).2 = minusQ X s := by
    cases s
    · exact l
    · exact r
  apply Matrix.ext
  rintro ⟨s,a⟩ ⟨t,j⟩
  simp only [assemble, Matrix.of_apply, e s, f s, plusQ, minusQ, key_twice]
  cases t <;> simp

end BHT10.Rational
