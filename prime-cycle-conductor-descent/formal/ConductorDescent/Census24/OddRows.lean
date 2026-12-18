module

public import ConductorDescent.Census24.OddOrientation

/-!
# All oriented four-slot rows on a palette of given size

The indices come in opposite pairs. Enumerating them in
nondecreasing order takes care of permutations of the slots.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- All oriented sorted rows on b magnitudes. -/
@[expose]
def rows (b : ℕ) : List (List ℕ) :=
  let n := 2*b + 1
  (List.range n).flatMap fun i =>
    (List.range' i (n-i)).flatMap fun j =>
      (List.range' j (n-j)).flatMap fun k =>
        (List.range' k (n-k)).flatMap fun r =>
          let l := [i,j,k,r]
          if preferred l then [l] else []

private theorem place_sorted (a : ℕ) {l : List ℕ} (h : l.Pairwise (· ≤ ·)) :
    (place a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [place]
  | cons b l ih =>
    obtain ⟨hb,ht⟩ := List.pairwise_cons.mp h
    rw [place]
    split
    · next ha =>
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_,h⟩
      rcases List.mem_cons.mp hx with rfl|hm
      · exact ha
      exact ha.trans (hb _ hm)
    next ha =>
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_,ih ht⟩
      rcases List.mem_cons.mp ((place_perm a l).mem_iff.mp hx) with rfl|hm
      · omega
      exact hb _ hm

theorem arrange_sorted (l : List ℕ) : (arrange l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [arrange]
  | cons a l ih => exact place_sorted _ ih

private theorem mem_rows {l : List ℕ} {b : ℕ} (hl : l.length = 4)
    (hs : l.Pairwise (· ≤ ·)) (hb : ∀ x ∈ l, x ≤ 2*b) (ht : preferred l = true) :
    l ∈ rows b := by
  obtain ⟨i,j,k,r,rfl⟩ := List.length_eq_four.mp hl
  simp [List.pairwise_cons] at hs
  have hi := hb r (by simp)
  simp only [rows, List.mem_flatMap, List.mem_range, List.mem_range'_1]
  refine ⟨i,?_,j,?_,k,?_,r,?_,?_⟩
  all_goals first | omega | simp [ht]

variable {q : ℕ} {p : List ℕ} {xs ys : Slots q}

theorem row_mem (h : Trial xs ys) (hp : On p xs ys) (hs : preferred (row p xs) = true) :
    row p xs ∈ rows p.length := by
  refine mem_rows ?_ (arrange_sorted _) ?_ hs
  · rw [row, (arrange_perm _).length_eq, List.length_map, h.length.1]
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((arrange_perm _).mem_iff.mp hx)
  exact hp.code_bound ha

end ConductorDescent.Census24.OddLabels
