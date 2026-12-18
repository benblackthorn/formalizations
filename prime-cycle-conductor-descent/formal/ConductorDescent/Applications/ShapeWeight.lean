module

public import ConductorDescent.Applications.BlockWeight
public import ConductorDescent.Applications.ColorShapes

/-!
# Evaluating the energy identity at label level

The completed pentagons give uniform multiplicity on each
nonidentity label. The sign product determines which row of
the energy table applies.
-/

public section

namespace ConductorDescent

/-- Sum of the local weights, counted once per occupied label. -/
@[expose]
noncomputable def rowWeight (W : CyclicTime 24 → ℂ) : ℤ :=
  ∑ u ∈ Finset.univ.image (fifthWord W),
    blockWeight (occurrences (fifthWord W) u) (imbalance (fifthWord W) u)

variable {W : CyclicTime 24 → ℂ} {u : ℂ}

private theorem count_all (m : ℕ) (hm : ∀ z ∈ colorSet W u, occurrences W z = m) :
    (colorSet W u).card * m = occurrences (fifthWord W) u := by
  rw [← color_count, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun z hz => (hm z hz).symm

theorem ColorShape.nonidentity (hs : ColorShape W) (hu : u ≠ 1)
    {z : ℂ} (hz : z ^ 5 = u) :
    occurrences (fifthWord W) u = 5 * occurrences W z := by
  have hn : z ≠ 1 := fun he => hu (by rw [← hz, he, one_pow])
  have ht := physical_label hs.split z
  rw [hz, ite_eq_right hu, ite_eq_right hn, add_zero, add_zero] at ht
  exact ht

private theorem ordinary_weight (hs : ColorShape W) (hu : u ≠ 1)
    (hz : u ∈ Finset.univ.image (fifthWord W)) :
    blockWeight (occurrences (fifthWord W) u) (imbalance (fifthWord W) u) =
      5 * colorEnergy W u - imbalance (fifthWord W) u ^ 2 := by
  obtain ⟨x, hx⟩ := colors_nonempty hz
  have hpos := color_pos hx
  have hmax := hs.bound x
  have he := hs.nonidentity hu (Finset.mem_filter.mp hx).2
  have hn (z : ℂ) (hf : z ∈ colorSet W u) : occurrences W z = occurrences W x := by
    have := hs.nonidentity hu (Finset.mem_filter.mp hf).2
    omega
  have hc := count_all _ hn
  by_cases hsx : occurrences W x = 1
  · rw [hsx] at he hc
    exact weight_of_signs 1 (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
      (fun z hf => (parity_single ((hn z hf).trans hsx)).2)
  have hdx : occurrences W x = 2 := by omega
  rw [hdx] at he hc
  have hd (z : ℂ) (hf : z ∈ colorSet W u) :
      (parityProduct W x = 1 ∧ (imbalance W z = 2 ∨ imbalance W z = -2)) ∨
      (parityProduct W x = -1 ∧ imbalance W z = 0) := by
    rw [hs.paired x z hdx ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hf).2.symm)]
    exact parity_double ((hn z hf).trans hdx)
  by_cases hp : parityProduct W x = 1
  · refine weight_of_signs 2 (Or.inr (Or.inr ⟨by omega, by omega, Or.inr rfl⟩)) ?_
    intro z hf
    exact ((hd z hf).resolve_right (fun h => by omega)).2
  · refine weight_of_signs 0 (Or.inr (Or.inr ⟨by omega, by omega, Or.inl rfl⟩)) ?_
    intro z hf
    exact Or.inl ((hd z hf).resolve_left (fun h => hp h.1)).2

theorem ColorShape.weight (hs : ColorShape W) :
    rowWeight W = 5 * signEnergy W - signEnergy (fifthWord W) := by
  rw [rowWeight, ← energy_sum, signEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases h : u = 1
  · subst u
    have ho (z : ℂ) (hz : z ∈ colorSet W 1) : occurrences W z = 1 :=
      hs.marked_single (Finset.mem_filter.mp hz).2 (color_pos hz)
    have hc := count_all 1 ho
    rw [mul_one, hs.marked] at hc
    exact weight_of_signs 1 (Or.inl ⟨hs.marked, hc, rfl⟩)
      (fun z hz => (parity_single (ho z hz)).2)
  exact ordinary_weight hs h hu

end ConductorDescent
