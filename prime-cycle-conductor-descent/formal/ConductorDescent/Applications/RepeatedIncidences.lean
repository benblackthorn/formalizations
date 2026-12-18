module

public import ConductorDescent.Applications.SlotMasks
import ConductorDescent.Applications.SlotContributions
import ConductorDescent.Applications.SlotDivisibility
import ConductorDescent.Applications.UniqueIncidence

/-!
# Repeated differences at length 24

Count ordered pairs of slots in each row. If a nontrivial ratio
occurred only once, all differences between two masks of that
row would have multiplicities divisible by five.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 24 → ℂ}

/-- Every occupied nonidentity ratio has two or more incidences. -/
theorem repeated_incidences (hp : SplitPair 5 A B)
    (s : CycleSlots (completedRow A) 5 5) (r : CycleSlots (completedRow B) 5 5)
    {z : ℂ} (hz : z ≠ 1) :
    (incidences s.label z).card + (incidences r.label z).card ≠ 1 := by
  let C := (incidences s.label z).disjSum (incidences r.label z)
  let f := Sum.elim
    (fun e : Fin 5 × Fin 5 => differenceCount (slotMask s e.1) (slotMask s e.2))
    (fun e : Fin 5 × Fin 5 => differenceCount (slotMask r e.1) (slotMask r e.2))
  have hd (d : ZMod 24) : 5 ∣ ∑ i ∈ C, f i d := by
    obtain ⟨t, rfl⟩ := neg_surjective d
    simp only [C, f, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
      slot_contribution s, slot_contribution r]
    exact physical_bins hp (dvd_refl _) _ hz
  intro h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by rw [Finset.card_disjSum]; exact h : C.card = 1)
  have hd' (d : ZMod 24) : 5 ∣ f i d := by
    simpa only [hi, Finset.sum_singleton] using hd d
  have hs {W : CyclicTime 24 → ℂ} (u : CycleSlots (completedRow W) 5 5) (k : Fin 5) :
      (slotMask u k).card = 4 ∨ (slotMask u k).card = 5 :=
    (slot_size u k).imp And.right And.right
  rcases i with e | e
  · exact unique_incidence_impossible (hs s e.1) (hs s e.2) hd'
  exact unique_incidence_impossible (hs r e.1) (hs r e.2) hd'

end ConductorDescent
