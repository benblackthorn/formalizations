module

public import ConductorDescent.Applications.UnpairedBlock
import ConductorDescent.Applications.CycleOccurrences

/-!
# A pair of opposite single slots

Suppose a label and its distinct inverse each occur five times
on the first row and never on the second. The letters above the
two labels are paired by inversion. Their position differences
are independent of the letter, yielding a nonzero translation.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ} {r : ℕ} {v z : ℂ}

private theorem single_letter (hp : SplitsIntoCycles r 5 (completedRow A))
    (hv : v ≠ 1) (hc : (physicalBlock A 5 v).card = 5) (hz : z ^ 5 = v) :
    ∀ x, A (Multiplicative.ofAdd x) = z ↔ x = siteMoment A z := by
  have hn : z ≠ 1 := by rintro rfl; exact hv (hz.symm.trans (one_pow _))
  have he := label_multiplicity hp z
  rw [completed_occurrences _ hn, occurrences_sum, Fintype.sum_option, hz,
    ← Multiplicative.ofAdd.sum_comp] at he
  simp only [completedRow, Option.elim_none, Option.elim_some, one_pow, ite_eq_right hv.symm,
    zero_add] at he
  rw [physicalBlock, labelBlock, Finset.card_filter] at hc
  have ht : occurrences A z = 1 := by
    have := hc.symm.trans he
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show
    (Finset.univ.filter fun i => A i = z).card = 1 from ht)
  intro x
  rw [siteMoment, ← Finset.sum_filter, hi, Finset.sum_singleton]
  have hh := Finset.ext_iff.mp hi (Multiplicative.ofAdd x)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    ← Multiplicative.toAdd.injective.eq_iff] using! hh

private theorem moment_on_first (hb : ∀ i, B i ^ 5 ≠ v) (hb' : ∀ i, B i ^ 5 ≠ v⁻¹)
    (hz : z ^ 5 = v) :
    signedMoment A B z = siteMoment A z - siteMoment A z⁻¹ := by
  have h₁ (i) : B i ≠ z := fun h => hb _ (by rw [h, hz])
  have h₂ (i) : B i ≠ z⁻¹ := fun h => hb' _ (by rw [h, inv_pow, hz])
  simp only [signedMoment, siteMoment, ite_eq_right (h₁ _), ite_eq_right (h₂ _),
    Finset.sum_const_zero, sub_zero, add_zero]

theorem translated_singles (hp : SplitPair r A B) (hv : v ≠ 1) (hn : v ≠ v⁻¹)
    (ha : (physicalBlock A 5 v).card = 5) (ha' : (physicalBlock A 5 v⁻¹).card = 5)
    (hb : ∀ i, B i ^ 5 ≠ v) (hb' : ∀ i, B i ^ 5 ≠ v⁻¹) :
    ∃ τ : ZMod 29, τ ≠ 0 ∧
      (physicalBlock A 5 v).image (fun x => x + τ) = physicalBlock A 5 v⁻¹ := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (physicalBlock A 5 v).card by omega)
  let a := Multiplicative.ofAdd x
  let τ := -signedMoment A B (A a)
  have ht (i) : A i ≠ 0 := norm_ne_zero_iff.mp (by rw [hp.1]; exact one_ne_zero)
  have hz : A a ^ 5 = v := physical_mem.mp hx
  have hs (y : ZMod 29) (hy : y ∈ physicalBlock A 5 v) :
      y + τ ∈ physicalBlock A 5 v⁻¹ := by
    let z := A (Multiplicative.ofAdd y)
    have he : z ^ 5 = v := physical_mem.mp hy
    have hi : z⁻¹ ^ 5 = v⁻¹ := by rw [inv_pow, he]
    have hm := hp.moment_balance (ht a) (ht (Multiplicative.ofAdd y))
      (hz ▸ hv) (hz.trans he.symm)
    have h₁ := (single_letter hp.2.2.1 hv ha he y).mp rfl
    have h₂ := (single_letter hp.2.2.1 (inv_ne_one.mpr hv) ha' hi
      (siteMoment A z⁻¹)).mpr rfl
    have ht' : y + τ = siteMoment A z⁻¹ := by
      unfold τ
      rw [hm, moment_on_first hb hb' he, ← h₁]
      rw [neg_sub, add_sub_cancel]
    rw [ht', physical_mem, h₂, hi]
  refine ⟨τ, fun h => hn ?_, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · have he := hs x hx
    rw [h, add_zero, physical_mem] at he
    exact hz.symm.trans he
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hs j hj
  rw [Finset.card_image_of_injective _ (add_left_injective _), ha, ha']

end ConductorDescent
