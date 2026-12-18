module

public import ConductorDescent.Applications.RefinementSparse
import ConductorDescent.Applications.DigitBinary
import ConductorDescent.Applications.MotionScale

/-!
# Height bound two

At this bound at least one row of an active motion attains all four
residues. If both rows were even we could first divide the frame by two.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {a : ℕ}

private theorem binary_row (hu : Unsplit 4 U) (hl : ∀ i, |U i| ≤ (2 : ℕ))
    (hz : ∃ i, U i = 0) (ho : 0 < (oddSites U).card) :
    ∃ u, (u = 1 ∨ u = -1) ∧ U = signed (oddSites U) u := by
  obtain ⟨k, hk⟩ := hz
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ho
  let j := Multiplicative.ofAdd i
  have he : U j % 2 = 1 := Int.odd_iff.mp (odd_mem.mp hi)
  have hb := abs_le.mp (hl j)
  refine ⟨U j, by omega, ?_⟩
  funext l
  have hc := abs_le.mp (hl l)
  have hm : l.toAdd ∈ oddSites U ↔ U l % 2 = 1 := odd_mem.trans Int.odd_iff
  rw [signed]
  split
  · next h =>
    have hh := hu l j ((hm.mp h).trans he.symm)
    omega
  next h =>
    have hn := mt hm.mpr h
    have hh := hu l k (by omega)
    omega

private theorem odd_small (hf : Frame A B U V (5 ^ a)) (hl : Limited U V 2)
    (ho : OddPair (oddSites U) (oddSites V)) (hs : ¬Full U) (ht : ¬Full V) : False := by
  have hc := hf.counts 0
  obtain ⟨hx, hy⟩ := sparse_codes ho hc hs ht
  obtain ⟨u, hu, he⟩ := binary_row hx hl.1 hc.marks.1 ho.first.1
  obtain ⟨v, hv, hg⟩ := binary_row hy hl.2 hc.marks.2 ho.second.1
  apply no_binary a
  refine ⟨A, B, _, _, u * v, ho, ?_, hf.divide (u := u) (by omega) ?_ ?_⟩
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  · intro i
    conv => lhs; rw [he]
    simp only [signed]
    split <;> simp
  intro i
  conv => lhs; rw [hg]
  simp only [signed]
  split <;> rcases hu with rfl | rfl <;> simp

private theorem reduce (hl : ∀ i, |U i| ≤ (2 : ℕ)) (he : ∀ i, U i % 2 ≠ 1) :
    (∀ i, U i = 2 * (U i / 2)) ∧ (∀ i, |U i / 2| ≤ (2 : ℕ)) ∧
      ¬Full (fun i => U i / 2) := by
  refine ⟨fun i => ?_, fun i => ?_, fun h => ?_⟩
  · have := he i
    omega
  · have := abs_le.mp (hl i)
    rw [abs_le]
    omega
  obtain ⟨i, hi⟩ := h 2
  change U i / 2 % 4 = 2 at hi
  have := abs_le.mp (hl i)
  omega

theorem full_of_small (hf : Frame A B U V (5 ^ a)) (hl : Limited U V 2)
    (hu : Active U) : Full U ∨ Full V := by
  by_contra! hs
  by_cases ho : ∃ i, Odd (U i) ∨ Odd (V i)
  · exact odd_small hf hl ((hf.counts 4).odd_pair ho) hs.1 hs.2
  simp only [Int.odd_iff, not_exists, not_or] at ho
  obtain ⟨hx, hl₁, hs₁⟩ := reduce hl.1 (fun i => (ho i).1)
  obtain ⟨hy, hl₂, hs₂⟩ := reduce hl.2 (fun i => (ho i).2)
  have hg := hf.divide (u := 2) (X := fun i => U i / 2) (Y := fun i => V i / 2)
    (by decide) hx hy
  apply odd_small hg ⟨hl₁, hl₂⟩ _ hs₁ hs₂
  obtain ⟨i, hi⟩ := hu
  refine (hg.counts 4).odd_pair ⟨i, Or.inl (Int.odd_iff.mpr ?_)⟩
  have := abs_le.mp (hl.1 i)
  have := hx i
  omega

end ConductorDescent.Refinement
