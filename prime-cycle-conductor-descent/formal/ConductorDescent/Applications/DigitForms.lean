module

public import ConductorDescent.Applications.DigitTiles

/-!
# The 32 restricted quadratics

Four forms are the full rows and their moving blocks.
The others sum the squares of the marked differences on both
rows at one nonzero lag.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- The full array for a given quadratic. -/
@[expose]
def raw (B : Batch) (d : ℕ) (R : ℕ → Lanes) (r : ℕ) : Lanes :=
  if r < 2 then total (point B d R (decide (r = 1))) 29
  else if r < 4 then
    let b := decide (r = 3)
    total (fun i => retain (repeatBits B.width (d * d) (moving B b i))
      (point B d R b i)) 29
  else plus (total (edge B d R false (r - 3)) 29) (total (edge B d R true (r - 3)) 29)

variable {B : Batch} {R : ℕ → Lanes} {p d : ℕ} {u v : ResidueWord} {y : Word}

private theorem full (h : Encodes B p d R u v y) (hp : p < B.width) (b : Bool) :
    form B.width p d (total (point B d R b) 29) y = ∑ i, part b u v i ^ 2 := by
  rw [form_total, ← time_sum]
  exact Finset.sum_congr rfl fun _ hi => h.point hp (Finset.mem_range.mp hi) b

private theorem interior (h : Encodes B p d R u v y) (hp : p < B.width) (b : Bool) :
    form B.width p d (total (fun i => retain (repeatBits B.width (d * d) (moving B b i))
      (point B d R b i)) 29) y =
      movingMoment (height (B.row p) (B.code p) b) (part b u v) 2 := by
  rw [form_total, movingMoment, ← time_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh := Finset.mem_range.mp hi
  simp only [form_retain hp, moving_bit hp hh, h.point hp hh]
  exact ite_not _ _ _

private theorem crossing (h : Encodes B p d R u v y) (hp : p < B.width) (b : Bool) (t : ℕ) :
    form B.width p d (total (edge B d R b t) 29) y =
      directedMoment (height (B.row p) (B.code p) b) (part b u v) 2 (time t) := by
  rw [form_total, directedMoment, ← time_sum]
  exact Finset.sum_congr rfl fun _ hi => h.edge hp (Finset.mem_range.mp hi) b t

theorem Encodes.forms (h : Encodes B p d R u v y) (hp : p < B.width)
    (hs : Solution (B.row p) (B.code p) u v) (r : ℕ) (hr : r < 32) :
    form B.width p d (raw B d R r) y = 0 := by
  rw [raw]
  split
  · rw [full h hp]
    cases decide (r = 1)
    · exact hs.quadratic.first
    exact hs.quadratic.second
  split
  · dsimp only
    rw [interior h hp]
    cases decide (r = 3)
    · exact hs.quadratic.firstMoving
    exact hs.quadratic.secondMoving
  rw [form_plus, crossing h hp, crossing h hp]
  exact hs.quadratic.lags _ (time_nontrivial (by omega) (by omega))

end ConductorDescent.DigitCheck
