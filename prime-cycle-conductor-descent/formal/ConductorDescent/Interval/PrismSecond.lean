module

public import ConductorDescent.Interval.PrismMarks

/-!
# Two traces of the unknown words from a pair of known words

Twenty-five products contribute to the cross term of the
two marked grades. Their three time populations are nonnegative.
The second test runs only on survivors of the first.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Frequency zero retained as a pair, followed by the other six pairs. -/
abbrev Packet := (R × R) × List (R × R)

/-- Transform of a word for both trace tests. -/
@[expose]
def packet (l : List Nine.Triple) : Packet :=
  (evaluate 0 colours l, indices.map fun j => evaluate j colours l)

/-- All cross terms obtainable by placing twenty-five products at three times. -/
@[expose]
def terms : List R :=
  (List.range 26).flatMap fun x => (List.range (26-x)).map fun y =>
    ↑x + tau (.ofAdd 1) * ↑y + tau (.ofAdd 2) * ↑(25-x-y)

/-- Test both the power and the cross term. -/
@[expose]
def feasible (a b : Packet) : Bool :=
  passes (power a.1,a.2) (power b.1,b.2) &&
    let p := accumulate between a.2 b.2
    let q := p.2 + p.1*(a.1.1*b.1.2)
    terms.any fun t => decide (q = p.1 * (7*t))

variable {A B : Grid} {D E : Strip}

private theorem range (h : Diagram A B D E equal) :
    ∑ c, value A 0 c * dual B 0 c ∈ terms := by
  rw [value_overlaps, three, tau_one, one_mul]
  have e := sum_overlaps h
  rw [Nine.three_sum] at e
  refine List.mem_flatMap.mpr ⟨_, List.mem_range.mpr
    (show overlaps A B 1 < 26 by omega), List.mem_map.mpr ⟨_,
      List.mem_range.mpr (show overlaps A B (.ofAdd 1) < 26 - overlaps A B 1 by omega),?_⟩⟩
  rw [show 25 - overlaps A B 1 - overlaps A B (.ofAdd 1) = overlaps A B (.ofAdd 2) by omega]

theorem packet_eq (A : Grid) (i : Fin 7) :
    packet (line A i) = (entry A i 0, indices.map (entry A i)) := by
  exact congrArg (fun f : Fin 7 → R × R => (f 0,indices.map f)) (evaluate_eq A i)

theorem feasible_of (h : Diagram A B D E equal) :
    feasible (packet (line A 1)) (packet (line B 1)) = true := by
  rw [packet_eq, packet_eq, feasible, Bool.and_eq_true]
  refine ⟨necessary h sparse sparse 1 (.inr rfl)
    (bounded (i := 0) h.left rfl (.inl rfl)), ?_⟩
  refine List.any_eq_true.mpr ⟨_, range h, decide_eq_true ?_⟩
  have eq := accumulate_eq between (entry A 1) (entry B 1)
    (fun j => direct A 0 j * reverse B 0 j) indices
    (fun j m => exchange h j fun z => by subst j; exact (by decide : 0 ∉ indices) m)
  have z : (entry A 1 0).1 * (entry B 1 0).2 = direct A 0 0 * reverse B 0 0 := by
    simp only [entry, (cancel h.left sparse).1, (cancel h.right sparse).2, neg_mul_neg]
  dsimp only at eq ⊢
  rw [eq,z, ← mul_add, sum_indices, cross_sum]

end ConductorDescent.Interval.Prism
