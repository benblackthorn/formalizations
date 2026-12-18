module

public import ConductorDescent.Applications.CycleSlots
public import ConductorDescent.Applications.TableMultiplicity
public import ConductorDescent.Statements.CyclicPairs

/-!
# Physical masks and ordered incidences

Each completed pentagon has a five-site mask except the one containing
the added occurrence of one. In a nonidentity label bin no ordered
incidence can have the marked slot at both ends.
-/

public section

namespace ConductorDescent

variable {n r L : ℕ} [NeZero n] {A : CyclicTime n → ℂ}

/-- The physical support of a numbered cycle. -/
@[expose]
def slotMask (s : CycleSlots (completedRow A) L r) (i : Fin r) : Finset (ZMod n) :=
  Finset.univ.filter fun x => s.slot (some (Multiplicative.ofAdd x)) = i

/-- Slot pairs with first label times the conjugate of the second equal to `z`. -/
@[expose]
noncomputable def incidences (u : Fin r → ℂ) (z : ℂ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun e => u e.1 * star (u e.2) = z

theorem slot_size (s : CycleSlots (completedRow A) L r) (i : Fin r) :
    (s.slot none = i ∧ (slotMask s i).card = 4) ∨
      (s.slot none ≠ i ∧ (slotMask s i).card = 5) := by
  have hc := s.five i
  rw [Finset.card_filter, Fintype.sum_option, ← Multiplicative.ofAdd.sum_comp] at hc
  rw [slotMask, Finset.card_filter]
  by_cases he : s.slot none = i
  · rw [ite_eq_left he] at hc
    exact Or.inl ⟨he, by omega⟩
  rw [ite_eq_right he, zero_add] at hc
  exact Or.inr ⟨he, hc⟩

theorem incidence_table {A : CyclicTime 29 → ℂ}
    (s : CycleSlots (completedRow A) L 6)
    {e : Fin 6 × Fin 6} {z : ℂ} (hz : z ≠ 1) (he : e ∈ incidences s.label z) :
    SlotTable (differenceCount (slotMask s e.1) (slotMask s e.2)) := by
  have hn : e.1 ≠ e.2 := by
    intro heq
    apply hz
    rw [← (Finset.mem_filter.mp he).2, heq, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, s.unit, one_pow, Complex.ofReal_one]
  have ha := slot_size s e.1
  have hb := slot_size s e.2
  apply slot_table
  · exact ha.imp And.right And.right
  · exact hb.imp And.right And.right
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact (hn (ha.1.symm.trans hb.1)).elim
    exact Or.inr hb.2
  exact Or.inl ha.2

end ConductorDescent
