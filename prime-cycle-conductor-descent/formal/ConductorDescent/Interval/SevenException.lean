module

public import ConductorDescent.Interval.SevenDistinct
public import ConductorDescent.Interval.TriangleSliceCount
import ConductorDescent.Boundary.Slices

/-!
# At most one of the seven slices can omit a shortest slice

An omitted singleton costs at least eight letters. For a shortest
slice of size two supported at a single cube label, two omissions
would cost at least four letters each. Equality forces eighteen
distinct entries, excluded by the repetition at the endpoint.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {X : Multiset ℂ} {Y : Fin 7 → Multiset ℂ}
  {i j u : Fin 7} {a : ℂ}

private theorem two_costs (ne : i ≠ j) (f : Fin 7 → ℕ) {m d : ℕ}
    (min : ∀ r, m ≤ f r) (l : m + d ≤ f i) (r : m + d ≤ f j) :
    7 * m + d + d ≤ ∑ k, f k ∧
      ((∑ k, f k) = 7 * m + d + d →
        ∀ k, f k = m + (if k = i then d else 0) + (if k = j then d else 0)) := by
  let g := fun k => m + (if k = i then d else 0) + (if k = j then d else 0)
  have le (k) : g k ≤ f k := by
    dsimp only [g]
    by_cases ki : k = i
    · simpa [ki, ne] using l
    by_cases kj : k = j
    · simpa [kj, Ne.symm ne] using r
    simpa [ki, kj] using min k
  have total : ∑ k, g k = 7 * m + d + d := by simp [g, sum_add_distrib]
  rw [← total]
  exact ⟨sum_le_sum (fun k _ => le k), fun h k =>
    ((sum_eq_sum_iff_of_le (fun t _ => le t)).mp h.symm k (mem_univ k)).symm⟩

private theorem eight_cost (left : AllLetters 15 X) {Z : Multiset ℂ}
    (right : AllLetters 15 Z) (same : X.sum = Z.sum)
    (one : X.card = 1) (miss : ¬ X ≤ Z) : 8 ≤ Z.card := by
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.mp one
  rw [Multiset.singleton_le] at miss
  rw [Multiset.sum_singleton] at same
  by_contra! h
  have := (missing (by decide : Odd 15) (by decide) (left z (by simp))
    right h.le same.symm miss).1
  omega

theorem at_most_one (letters : ∀ i, AllLetters 15 (Y i))
    (same : ∀ i j, (Y i).sum = (Y j).sum)
    (parts : X = ∑ i, (Y i).map (fun z => (root (7 * 15) ^ 15) ^ i.val * z))
    (small : X.card ≤ 18) (repeats : X.card = 18 → ¬ X.Nodup)
    (least : ∀ j, (Y u).card ≤ (Y j).card) (short : (Y u).card < 3)
    (single : powerImage 3 (Y u) = {a}) (mi : ¬ Y u ≤ Y i) (mj : ¬ Y u ≤ Y j) : i = j := by
  by_contra ne
  have mass : (∑ k, (Y k).card) ≤ 18 := by rw [← weight_of_slices _ _ parts]; exact small
  have positive : (Y u).card ≠ 0 := by
    intro h
    exact mi (by rw [Multiset.card_eq_zero.mp h]; exact zero_le)
  by_cases one : (Y u).card = 1
  · have left := eight_cost (letters u) (letters i) (same u i) one mi
    have right := eight_cost (letters u) (letters j) (same u j) one mj
    have too := (two_costs ne (fun k => (Y k).card) (m := 1) (d := 7)
      (by rw [← one]; exact least) left right).1
    omega
  have two : (Y u).card = 2 := by omega
  have outside {k} (miss : ¬ Y u ≤ Y k) : 4 ≤ ((powerImage 3 (Y k)).erase a).card :=
    four_outside single (cube_labels_needed (letters u) (letters k) short (same u k) miss)
  have long {k} (miss : ¬ Y u ≤ Y k) : 4 ≤ (Y k).card :=
    (outside miss).trans ((card_le_card (erase_subset _ _)).trans (cubes_le _))
  obtain ⟨cost, exact_cost⟩ := two_costs ne (fun k => (Y k).card) (m := 2) (d := 2)
    (by rw [← two]; exact least) (long mi) (long mj)
  specialize exact_cost (by omega)
  have full : X.card = 18 := by rw [weight_of_slices _ _ parts]; omega
  apply repeats full
  rw [parts]
  apply separate (by decide : Nat.Prime 7) (by decide : 0 < 15) (by decide) Y letters
  have distinct {k} (miss : ¬ Y u ≤ Y k) (four : (Y k).card = 4) :=
    distinct_at_four (letters u) (letters k) (same u k) two four single (outside miss)
  have di := distinct mi (by simpa [ne] using exact_cost i)
  have dj := distinct mj (by simpa [Ne.symm ne] using exact_cost j)
  intro k
  by_cases ki : k = i
  · exact ki ▸ di.2
  by_cases kj : k = j
  · exact kj ▸ dj.2
  have two' : (Y k).card = 2 := by simpa [ki, kj] using exact_cost k
  have sub : Y u ≤ Y k := by by_contra h; have := long h; omega
  rw [← Multiset.eq_of_le_of_card_le sub (by omega)]
  exact di.1

end ConductorDescent.Interval.Triangles
