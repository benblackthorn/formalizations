module

public import ConductorDescent.Applications.LabelBlocks
public import ConductorDescent.Applications.IsolatedLabel
import ConductorDescent.Applications.CycleOccurrences

/-!
# A block of ten sites with no partner

Take a nonidentity label that occurs only on one row and whose
inverse is absent. The same is true of any finer fifth-power
label it contains. Each finer label then uses at least ten sites,
so a block of size ten is a single fine label with each color
occurring twice.
-/

public section

namespace ConductorDescent

/-- A nonidentity label absent on the second row, with inverse absent on both. -/
@[expose]
def Unpaired (A B : CyclicTime 29 → ℂ) (L : ℕ) (v : ℂ) : Prop :=
  v ≠ 1 ∧ (∀ i, A i ^ L ≠ v⁻¹) ∧ (∀ i, B i ^ L ≠ v) ∧ (∀ i, B i ^ L ≠ v⁻¹)

variable {A B : CyclicTime 29 → ℂ} {L r : ℕ} {v z : ℂ}

theorem physical_mem {x : ZMod 29} :
    x ∈ physicalBlock A L v ↔ A (Multiplicative.ofAdd x) ^ L = v :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem absent (h : ∀ i, A i ^ L ≠ v) (he : z ^ L = v) :
    occurrences A z = 0 ∧ siteMoment A z = 0 := by
  have hn (i) : A i ≠ z := fun eq => h i (by rw [eq, he])
  simp only [occurrences_sum, siteMoment, ite_eq_right (hn _), Finset.sum_const_zero, and_self]

theorem Unpaired.moments (h : Unpaired A B L v) (he : z ^ L = v) :
    pairCount A B z = occurrences A z ∧ pairCount A B z⁻¹ = 0 ∧
      signedMoment A B z = siteMoment A z := by
  have hi : z⁻¹ ^ L = v⁻¹ := by rw [inv_pow, he]
  obtain ⟨h₁, h₂⟩ := absent h.2.1 hi
  obtain ⟨h₃, h₄⟩ := absent h.2.2.1 he
  obtain ⟨h₅, h₆⟩ := absent h.2.2.2 hi
  simp only [pairCount, signedMoment, h₁, h₂, h₃, h₄, h₅, h₆, sub_zero, add_zero, and_self]

private theorem fine_size (hs : SplitPair r A B) (hz : z ^ 5 ≠ 1) :
    (physicalBlock A 5 (z ^ 5)).card = 5 * occurrences A z := by
  have he := label_multiplicity hs.2.2.1 z
  rw [completed_occurrences A (show z ≠ 1 from fun h => hz (by rw [h, one_pow])),
    occurrences_sum, Fintype.sum_option] at he
  simp only [completedRow, Option.elim_none, Option.elim_some, one_pow, ite_eq_right hz.symm,
    zero_add] at he
  rw [physicalBlock, labelBlock, Finset.card_filter, ← he, ← Multiplicative.ofAdd.sum_comp]
  rfl

theorem Unpaired.fine (h : Unpaired A B L v) (hs : SplitPair r A B)
    (hl : 5 ∣ L) (hc : (physicalBlock A L v).card ≤ 10) {x : CyclicTime 29}
    (hx : A x ^ L = v) :
    A x ^ 5 ≠ 1 ∧ occurrences A (A x) = 2 ∧
      physicalBlock A 5 (A x ^ 5) = physicalBlock A L v := by
  obtain ⟨k, rfl⟩ := hl
  have hg : A x ^ 5 ≠ 1 := fun he => h.1 (by rw [← hx, pow_mul, he, one_pow])
  have hn : A x ≠ 0 := norm_ne_zero_iff.mp (by rw [hs.1]; exact one_ne_zero)
  have hp : 0 < occurrences A (A x) :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨hp₁, hp₂, _⟩ := h.moments hx
  have hk : occurrences A (A x) ≠ 1 := by
    intro he
    have := (hs.inverse_label hn hg (hp₁.trans he)).1
    omega
  have hsub : physicalBlock A 5 (A x ^ 5) ⊆ physicalBlock A (5 * k) v := by
    intro y hy
    exact physical_mem.mpr (by rw [pow_mul, physical_mem.mp hy, ← pow_mul, hx])
  have hl := Finset.card_le_card hsub
  have he := fine_size hs hg
  exact ⟨hg, by omega, Finset.eq_of_subset_of_card_le hsub (by omega)⟩

end ConductorDescent
