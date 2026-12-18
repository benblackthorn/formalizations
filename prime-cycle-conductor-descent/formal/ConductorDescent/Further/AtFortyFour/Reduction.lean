module

public import ConductorDescent.Further.FortyFour
public import ConductorDescent.Further.AtFortyFour.Higher
import ConductorDescent.Further.AtFortyFour.Five

/-!
# Comparing the two least exponents

Read the two conductors in the larger alphabet. In a strict
inequality that alphabet has at least two digits and the smaller
row uses only multiples of the prime.
-/

public section

namespace ConductorDescent.FortyFour

variable {G : Type*} [Fintype G] [CommGroup G] {p a : ℕ}

private theorem compare_one (hp : p.Prime) (odd : Odd p) (pos : 1 ≤ a)
    (size : Fintype.card G = 44) (excluded : ∀ n : ℕ, Higher p n G → False)
    (A B : G → ℂ) (pair : (A,B) ∈ normalizedPairs (p ^ a) G) :
    rowConductor B ≤ rowConductor A := by
  obtain ⟨small, _, _, i, lo, _, eq, left⟩ :=
    row_at_forty_four p a G hp odd pos size A pair.1.1 pair.2.1
  obtain ⟨_, _, _, j, _, _, er, right⟩ :=
    row_at_forty_four p a G hp odd pos size B pair.1.2.1 pair.2.2
  rw [eq, er]
  by_cases le : j ≤ i
  · exact Nat.pow_le_pow_right hp.pos le
  obtain ⟨n, rfl⟩ : ∃ n, j = n+2 := ⟨j-2, by omega⟩
  have low := (left (n+1)).mpr (by omega)
  have high : ¬ IsRow (p ^ (n+1)) B := fun h => by
    have := (right (n+1)).mp h
    omega
  have both : (A,B) ∈ normalizedPairs (p ^ (n+2)) G :=
    ⟨⟨(left _).mpr (by omega), (right _).mpr le_rfl, pair.1.2.2⟩, pair.2⟩
  obtain ⟨h⟩ := higher_of_rows hp small size both low high
  exact (excluded n h).elim

theorem agree (hp : p.Prime) (odd : Odd p) (pos : 1 ≤ a)
    (size : Fintype.card G = 44) (excluded : ∀ n : ℕ, Higher p n G → False)
    (A B : G → ℂ) (pair : (A,B) ∈ normalizedPairs (p ^ a) G) :
    rowConductor A = rowConductor B := by
  refine le_antisymm (compare_one hp odd pos size excluded B A ?_)
    (compare_one hp odd pos size excluded A B pair)
  refine ⟨⟨pair.1.2.1, pair.1.1, ?_⟩, pair.2.2, pair.2.1⟩
  intro t ht
  rw [add_comm]
  exact pair.1.2.2 t ht

theorem at_five (pos : 1 ≤ a) (size : Fintype.card G = 44)
    (A B : G → ℂ) (pair : (A,B) ∈ normalizedPairs (5 ^ a) G) :
    rowConductor A = rowConductor B :=
  agree Nat.prime_five (by decide) pos size (fun _ => no_five) A B pair

end ConductorDescent.FortyFour
