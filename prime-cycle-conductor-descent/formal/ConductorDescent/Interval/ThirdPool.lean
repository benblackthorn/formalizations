module

public import ConductorDescent.Interval.ThirdIndex
public import ConductorDescent.Interval.ThirdAlign
public import ConductorDescent.Interval.ThirdLower

/-!
# Combining the tests on three fibres

After selecting origins, every admissible pair of population tables
for a valid shape occurs in the filtered product of the two lists.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Row pairs which survive congruences, incidence alignment and support. -/
@[expose]
def pool (p : Shape) : List (Row × Row) :=
  let s := simple p
  let x := eligible s p.1
  let y := eligible s p.2
  let k := index s false p.1
  let l := index s true p.2
  let left := keep x y k l
  let right := keep y x l k
  left.flatMap fun a =>
    (right.filter fun b => decide (k a = l b) &&
      compatible p.1 p.2 a b && compatible p.2 p.1 b a && occupied p a b).map (a, ·)

variable {A B : Grid} {D E : Strip} {p : Shape}

theorem pool_read (h : Diagram A B D E p) (v : Valid p.1) (w : Valid p.2)
    (x : Begins D p.1.2.1) (y : Begins E p.2.2.1) :
    (read D p.1, read E p.2) ∈ pool p := by
  have left : read D p.1 ∈ eligible (simple p) p.1 := by
    unfold eligible
    split
    next s =>
      refine List.mem_filter.mpr ⟨read_mem h.left v x, decide_eq_true ?_⟩
      have := energy_both h v w s
      have := energy_low h.right w
      omega
    exact read_mem h.left v x
  have right : read E p.2 ∈ eligible (simple p) p.2 := by
    unfold eligible
    split
    next s =>
      refine List.mem_filter.mpr ⟨read_mem h.right w y, decide_eq_true ?_⟩
      have := energy_both h v w s
      have := energy_low h.left v
      omega
    exact read_mem h.right w y
  have eq := index_read h v w
  refine List.mem_flatMap.mpr ⟨_, kept left right eq, List.mem_map.mpr ⟨_,
    List.mem_filter.mpr ⟨kept right left eq.symm, ?_⟩, rfl⟩⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨eq, compatible_read h.timed h.left h.right v w⟩,
    compatible_read h.timed.swap h.right h.left w v⟩, occupied_read h v w⟩

end ConductorDescent.Interval.Third
