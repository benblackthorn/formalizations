module

public import ConductorDescent.Applications.DigitFactors
public import ConductorDescent.Applications.DigitConvolve
public import ConductorDescent.Applications.DigitJoin

/-!
# Packing the projected equations

The two shifted factors are read at opposite time orientations
only on the first half of the row. The second half contributes
with a minus sign.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- The projection of a known factor. -/
@[expose]
def transform (B : Batch) (a b : Bool) (t : ℕ) : Lanes :=
  OddCatalog.small (fun r => total (fun i => times (operand B a b i)
    (kernel B.width a ((29 + r - i) % 29))) 29) t

/-- Coefficient of the first digit word in one projected equation. -/
@[expose]
def primary (B : Batch) (a : Bool) (t j : ℕ) : Lanes :=
  select (reversed B a) (transform B a true ((j + t) % 29))
    (transform B a true ((29 + t - j) % 29))

/-- Coefficient of the second digit word in one projected equation. -/
@[expose]
def secondary (B : Batch) (a : Bool) (t j : ℕ) : Lanes :=
  minus (transform B a false ((29 + t - j) % 29))

/-- A projected linear equation, one per chosen time in each factor. -/
@[expose]
def projectionRow (B : Batch) (a : Bool) (t : ℕ) : Lanes :=
  pair B.width (primary B a t) (secondary B a t)

variable {B : Batch} {p : ℕ} {u v : ResidueWord}

theorem at_transform (hp : p < B.width) (a b : Bool) (t : ℕ) :
    (transform B a b t).atBit p =
      convolution (projector a) (known (B.row p) (B.code p) a b) (time t) := by
  rw [transform, OddCatalog.small_eq, at_total, convolution_comm, convolution, ← time_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh := Finset.mem_range.mp hi
  rw [at_times, at_operand hp hh, kernel, OddCatalog.small_eq, at_uniform hp, time_sub hh]

private theorem left_sum (hp : p < B.width) (a : Bool) (t : ℕ) (u : ResidueWord) :
    rowScore p (primary B a t) u =
      ∑ i, (if direction (B.code p) a then convolution (projector a)
        (known (B.row p) (B.code p) a true) (i * time t) else
        convolution (projector a) (known (B.row p) (B.code p) a true) (i⁻¹ * time t)) * u i := by
  rw [← time_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [primary, at_select, reversed, bits_at hp, at_transform hp, at_transform hp,
    time_add, time_sub (Finset.mem_range.mp hi)]

private theorem right_sum (hp : p < B.width) (a : Bool) (t : ℕ) (v : ResidueWord) :
    rowScore p (secondary B a t) v =
      ∑ i, -convolution (projector a) (known (B.row p) (B.code p) a false) (i⁻¹ * time t) *
        v i := by
  rw [← time_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [secondary, at_minus, at_transform hp, time_sub (Finset.mem_range.mp hi)]

theorem Solution.project (h : Solution (B.row p) (B.code p) u v)
    (hp : p < B.width) (a : Bool) (t : ℕ) :
    score B.width p 58 (projectionRow B a t) (join u v) = 0 := by
  rw [projectionRow, score_pair hp, left_sum hp, right_sum hp]
  have he := congrFun (h.projections a) (time t)
  rw [projected_form] at he
  exact he

end ConductorDescent.DigitCheck
