module

public import ConductorDescent.Interval.FifteenColours

/-!
# Recovering the two permutations of the base labels

Each row has two zero-colour positions. Their labels and the appended
zero label give the triple of labels in either other colour.
-/

public section

namespace ConductorDescent.Interval.Fifteen

private def slot (s : Fin 3) (x : Fin 3 × Fin 3) : Option (CyclicTime 8) :=
  let i : Fin 8 := ![![![0, 0, 4], ![1, 2, 3], ![5, 6, 7]],
    ![![0, 0, 4], ![1, 3, 6], ![2, 5, 7]],
    ![![0, 0, 4], ![1, 2, 7], ![3, 5, 6]]] s x.1 x.2
  if x = (0, 0) then none else some (Multiplicative.ofAdd i)

private theorem slot_bijective (s : Fin 3) : Function.Bijective (slot s) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · unfold Function.Injective
    revert s
    decide +kernel
  · simp [Fintype.card_multiplicative, ZMod.card]

private theorem slot_colour : ∀ (s a i : Fin 3), Eight.completed (pattern s) (slot s (a, i)) = a :=
  by decide +kernel

private def tally (u v w b : Fin 5) : ℕ :=
  (if u = b then 1 else 0) + (if v = b then 1 else 0) + (if w = b then 1 else 0)

private theorem permutation : ∀ a b u v w : Fin 5,
    (∀ z, tally u v w z = tally 0 a b z) →
    ∃ i, u = triple a b i 0 ∧ v = triple a b i 1 ∧ w = triple a b i 2 := by
  intro a
  fin_cases a <;> decide +kernel

private def read (s : Fin 3) (U : Labels) (a i : Fin 3) : Fin 5 :=
  Eight.completed U (slot s (a, i))

private theorem slot_count (s : Fin 3) (U : Labels) (a : Fin 3) (b : Fin 5) :
    joint (Eight.completed (pattern s)) (Eight.completed U) a b =
      tally (read s U a 0) (read s U a 1) (read s U a 2) b := by
  rw [joint, Finset.card_filter, ← Equiv.sum_comp (Equiv.ofBijective (slot s) (slot_bijective s)),
    Fintype.sum_prod_type]
  simp only [Equiv.ofBijective_apply, slot_colour, ite_and, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_three]
  rfl

/-- A normalized sum above any of the three unshifted words forces
one of the 900 explicit fillings. -/
theorem filled_of_sum {ξ : ℂ} (h : IsPrimitiveRoot ξ 15) {s : Fin 3} {U : Labels}
    (sum : rowSum (decode ξ (pattern s) U) = -1) : Filled s U := by
  have eq (a : Fin 3) (b : Fin 5) :
      tally (read s U a 0) (read s U a 1) (read s U a 2) b = tally 0 (U 0) (U 4) b := by
    rw [← slot_count, (row_counts h sum).2 a b, slot_count]
    fin_cases s <;> rfl
  obtain ⟨i, hx, hy, hz⟩ := permutation _ _ _ _ _ (eq 1)
  obtain ⟨j, hu, hv, hw⟩ := permutation _ _ _ _ _ (eq 2)
  refine ⟨U 0, U 4, i, j, ?_⟩
  funext x
  fin_cases s <;> fin_cases x <;>
    first | rfl | exact hx | exact hy | exact hz | exact hu | exact hv | exact hw

end ConductorDescent.Interval.Fifteen
