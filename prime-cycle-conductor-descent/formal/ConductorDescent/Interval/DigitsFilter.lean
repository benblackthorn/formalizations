module

public import ConductorDescent.Interval.DigitsMasks
public import ConductorDescent.Interval.DigitsIncidence

/-!
# The finite grade tests

A pair survives only if every occupied nonzero difference
passes the two incidence tests and every compatible binary
mask passes the crossing tests.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49}
  {m r : Fin 7 → ℕ} {e : Fin 7 → Bool}

/-- All nonzero symmetric binary masks that vanish at grade zero. -/
@[expose]
def masks : List (Fin 7 → Bool) :=
  (List.range 7).map fun i =>
    let a := (i+1).testBit 0
    let b := (i+1).testBit 1
    let c := (i+1).testBit 2
    ![false, a, b, c, c, b, a]

/-- All three nonzero unsigned differences. -/
@[expose]
def magnitudes : List (Fin 7) := [1, 2, 3]

instance (m : Fin 7 → ℕ) (e : Fin 7 → Bool) : Decidable (Accepts m e) := by
  unfold Accepts
  infer_instance

instance (i j : ℕ) : Decidable (Sizes i j) := by
  unfold Sizes
  infer_instance

instance (m r : Fin 7 → ℕ) (e : Fin 7 → Bool) (d : Fin 7) :
    Decidable (Isolated m r e d) := by
  unfold Isolated Only Gap
  infer_instance

/-- Whether a mask respects all occupied pairs in a row. -/
@[expose]
def compatible (m : Fin 7 → ℕ) (e : Fin 7 → Bool) : Bool :=
  decide (Accepts m e)

/-- Check either ordering for the cardinalities of the selected slots. -/
@[expose]
def sizes (i j : ℕ) : Bool :=
  decide (Sizes i j ∨ Sizes j i)

/-- Check isolated masks in one ordering, with the empty selection second. -/
@[expose]
def alone (m r : Fin 7 → ℕ) (e : Fin 7 → Bool) : Bool :=
  decide (part r e = 0 → ∀ d, ¬ Isolated m r e d)

/-- The crossing test in both orders. -/
@[expose]
def binary (m r : Fin 7 → ℕ) (e : Fin 7 → Bool) : Bool :=
  !(compatible m e && compatible r e) ||
    (sizes (part m e) (part r e) && alone m r e && alone r m e)

/-- A sum over the seven grades in index order. -/
@[expose]
def total (f : Fin 7 → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6)))))

theorem total_eq (f : Fin 7 → ℕ) : total f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

/-- The incidence test at one magnitude. -/
@[expose]
def incidence (m r : Fin 7 → ℕ) (d : Fin 7) : Bool :=
  let n := total (fun j => m j * m (j - d)) + total (fun j => r j * r (j - d))
  decide (m d + m (-d) + r d + r (-d) ≠ 1) && decide (n = 0 ∨ 3 ≤ n)

/-- The tests on both rows. -/
@[expose]
def passes (m r : Fin 7 → ℕ) : Bool :=
  magnitudes.all (incidence m r) && masks.all (binary m r)

private theorem legal (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (zero : e 0 = false) : binary m r e := by
  unfold binary
  by_cases use : (compatible m e && compatible r e) = true
  · obtain ⟨l, s⟩ := Bool.and_eq_true_iff.mp use
    have x : Accepts m e := of_decide_eq_true l
    have y : Accepts r e := of_decide_eq_true s
    rw [use, Bool.not_true, Bool.false_or]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [sizes, decide_eq_true_eq] using h.sizes n left right zero x y
    · simp only [alone, decide_eq_true_eq]
      exact fun sz _ => h.no_isolated n left right zero x y sz
    simp only [alone, decide_eq_true_eq]
    exact fun sz _ => h.swap.no_isolated n right left zero y x sz
  simp [Bool.eq_false_iff.mpr use]

theorem Admissible.passes (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r) : passes m r := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro d hd
    have ne : d ≠ 0 := by
      intro eq
      rw [eq] at hd
      exact (by decide : (0 : Fin 7) ∉ magnitudes) hd
    simp only [incidence, total_eq]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.marked n left right ne),
      decide_eq_true (h.edges n left right ne)⟩
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact legal h n left right rfl

end ConductorDescent.Interval.Digits
