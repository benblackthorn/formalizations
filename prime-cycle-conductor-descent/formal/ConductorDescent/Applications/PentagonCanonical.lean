module

public import ConductorDescent.Applications.PentagonCode

/-!
# Every child has an admissible orientation

Choose the smaller of the two new halves. A translation by
the parent period makes that choice without altering the
record we started from.
-/

public section

namespace ConductorDescent.Pentagon.Grid

open Binary


namespace Stage

variable {s : Stage} {x i : ℕ} {turn : Prop} {F : Frame s.q (2*s.k)}

theorem Represents.within (h : s.Represents x F) (b : s.Basis) (hi : i < s.cells) :
    cell x i ≤ cell (s.source x) i := by
  obtain ⟨j, hj, d, hd, rfl⟩ := index_position b hi
  rw [h.both hj hd, ← h.first j hj d hd]
  exact Nat.le_add_right _ _

theorem Represents.mass (h : s.Represents x F) [NeZero s.q] (hf : Sized F)
    (j : ℕ) (hj : j < s.k) : total (s.count x j) s.alphabet = 12/s.k := by
  have ht := hf j
  rw [cyclic_sum] at ht
  have he : 24 / (2*s.k) = 12 / s.k := by rw [← Nat.div_div_eq_div_mul]
  rw [total_eq, ← he, ← ht]
  exact Finset.sum_congr rfl fun d hd => h.first _ hj _ (Finset.mem_range.mp hd)

theorem approved [NeZero s.q] (b : s.Basis) (ht : s.turn = true → turn) (hf : Fits turn F)
    (h : Displays (s.parents.getD i 0) (parent F)) (hi : i < 2^address)
    (hl : i < s.parents.length) (ho : s.front F ≤ s.front (roll s.k F)) :
    s.Admits (s.encode i F) := by
  have hh := represents_encode b h hi
  refine ⟨join_lt (front_lt b h) hi, by rwa [index_encode b h hi],
    fun _ hj => hh.within b hj, hh.mass hf.size,
    fun hu _ hj _ hd u => hh.half b (hf.half (ht hu)) hj hd u, ?_⟩
  rw [hh.other_eq b, encode, first_field (front_lt b h)]
  exact ho

theorem orientation (s : Stage) (F : Frame s.q (2*s.k)) :
    ∃ a, (a = 0 ∨ a = s.k) ∧ s.front (roll a F) ≤ s.front (roll s.k (roll a F)) := by
  rcases le_total (s.front F) (s.front (roll s.k F)) with h | h
  · exact ⟨0, Or.inl rfl, by rwa [roll_zero]⟩
  exact ⟨s.k, Or.inr rfl, by rwa [half_twice]⟩

theorem oriented [NeZero s.q] (b : s.Basis) (ht : s.turn = true → turn)
    (hf : Fits turn F) {r : ℕ} (hr : r ∈ s.parents) (hs : s.parents.length ≤ 2^address)
    (h : Displays r (parent F)) :
    ∃ a x, Step a ∧ s.source x = r ∧ s.Represents x (roll a F) ∧ s.Admits x := by
  obtain ⟨a, ha, ho⟩ := s.orientation F
  have hp : parent (roll a F) = parent F := by
    rcases ha with rfl | rfl
    · rw [roll_zero]
    exact half_parent b F
  have hn : Step a := ha.elim Or.inl (fun he => Or.inr (he ▸ b.resolution))
  obtain ⟨i, hi, hr⟩ := List.mem_iff_getElem.mp hr
  have hd : s.parents.getD i 0 = r := by simp [List.getD, hi, hr]
  have hu : Displays (s.parents.getD i 0) (parent (roll a F)) := by rwa [hd, hp]
  have hi' := hi.trans_le hs
  refine ⟨a, s.encode i (roll a F), hn, ?_, represents_encode b hu hi',
    approved b ht (hf.roll a) hu hi' hi ho⟩
  rwa [source, index_encode b hu hi']

end Stage

end ConductorDescent.Pentagon.Grid
