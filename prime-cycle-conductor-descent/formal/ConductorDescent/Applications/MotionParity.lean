module

public import ConductorDescent.Applications.MotionOddMasks
public import ConductorDescent.Applications.DifferenceCounts
import ConductorDescent.Applications.MotionHalves
import ConductorDescent.Applications.NonzeroProduct

/-!
# Opposite autocorrelations of the odd-site masks

At each lag a crossing is counted by one of the two endpoint
indicators unless both are one. Thus crossing counts determine
overlaps modulo five. A nonzero odd mask forces another by the
binary indicator theorem.
-/

public section

namespace ConductorDescent.Motion

/-- A pair of nonempty masks of size divisible by five, with
opposite autocorrelations modulo five. -/
structure OddPair (S T : Finset (ZMod 29)) : Prop where
  first : 0 < S.card ∧ S.card < 29 ∧ 5 ∣ S.card
  second : 0 < T.card ∧ T.card < 29 ∧ 5 ∣ T.card
  lags : ∀ t, 5 ∣ differenceCount S S t + differenceCount T T t

theorem overlap (S : Finset (ZMod 29)) (t : ZMod 29) :
    differenceCount S S t = ∑ i, if i ∈ S ∧ i + t ∈ S then 1 else 0 := by
  rw [← Finset.card_filter, differenceCount]
  symm
  apply Finset.card_bij (fun i _ => (i + t, i))
  · intro i hi
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hi).2
    exact mem_differenceFibre.mpr ⟨⟨hb, ha⟩, by simp⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  rintro ⟨i, j⟩ h
  obtain ⟨⟨hi, hj⟩, hg⟩ := mem_differenceFibre.mp h
  change i - j = t at hg
  have he : j + t = i := by rw [← hg, add_sub_cancel]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by rwa [he]⟩, Prod.ext he rfl⟩

theorem count_sum (S : Finset (ZMod 29)) (t : ZMod 29) :
    crossing S t + 2 * differenceCount S S t = 2 * S.card := by
  have hs : (∑ i : ZMod 29, if i ∈ S then 1 else (0 : ℕ)) = S.card := by simp
  have ht : (∑ i : ZMod 29, if i + t ∈ S then 1 else (0 : ℕ)) = S.card :=
    (Equiv.sum_comp (Equiv.addRight t) (fun i => if i ∈ S then 1 else (0 : ℕ))).trans hs
  have hm : 2 * S.card = (∑ i, if i ∈ S then 1 else (0 : ℕ)) +
      ∑ i : ZMod 29, if i + t ∈ S then 1 else 0 := by rw [hs, ht, two_mul]
  rw [hm, crossing, overlap, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : i + t ∈ S <;> simp [hi, hj]

variable {U V : Heights} {q M : ℕ} {S T : Finset (ZMod 29)}

private theorem force_nonempty (hs : 5 ∣ S.card) (ht : 5 ∣ T.card) (he : S.Nonempty)
    (hp : ∀ t, 5 ∣ differenceCount S S t + differenceCount T T t) :
    0 < T.card ∧ T.card < 29 ∧ 5 ∣ T.card := by
  have hb (Z : Finset (ZMod 29)) : Z.card ≤ 29 := by
    simpa [ZMod.card] using Z.card_le_univ
  have hl := hb T
  refine ⟨?_, by omega, ht⟩
  by_contra! hn
  obtain rfl : T = ∅ := Finset.card_eq_zero.mp (by omega)
  have h₁ : BlockSize S := ⟨Finset.card_pos.mpr he, by have := hb S; omega, Or.inl hs⟩
  apply nonzero_block_product h₁ h₁
  simpa only [differenceCount, differenceFibre, Finset.empty_product, Finset.filter_empty,
    Finset.card_empty, add_zero] using! hp

theorem Counts.odd_pair (hf : Counts 4 U V)
    (ho : ∃ i, Odd (U i) ∨ Odd (V i)) : OddPair (oddSites U) (oddSites V) := by
  obtain ⟨hs, ht, hv⟩ := hf.parity_counts
  have hp (t : ZMod 29) :
      5 ∣ differenceCount (oddSites U) (oddSites U) t +
        differenceCount (oddSites V) (oddSites V) t := by
    have h₁ := count_sum (oddSites U) t
    have h₂ := count_sum (oddSites V) t
    have h₃ := hv t
    omega
  have hp' (t : ZMod 29) :
      5 ∣ differenceCount (oddSites V) (oddSites V) t +
        differenceCount (oddSites U) (oddSites U) t := by
    rw [Nat.add_comm]
    exact hp t
  obtain ⟨i, hi | hi⟩ := ho
  · have h₂ := force_nonempty hs ht ⟨i.toAdd, odd_mem.mpr hi⟩ hp
    exact ⟨force_nonempty ht hs (Finset.card_pos.mp h₂.1) hp', h₂, hp⟩
  have h₁ := force_nonempty ht hs ⟨i.toAdd, odd_mem.mpr hi⟩ hp'
  exact ⟨h₁, force_nonempty hs ht (Finset.card_pos.mp h₁.1) hp, hp⟩

/-- A finite obstruction, including the two binary masks and every
height assigned to every occurrence. -/
@[expose]
def Selection (q M : ℕ) : Prop :=
  ∃ A B U V, Frame A B U V q ∧ Limited U V M ∧ Active U ∧ Active V ∧
    OddPair (oddSites U) (oddSites V)

theorem mobile_iff_selection (hq : q ≠ 0) : Mobile q M ↔ Selection q M := by
  constructor
  · intro h
    obtain ⟨A, B, U, V, hf, hl, hu, hv, ho⟩ := h.odd
    have hg := hf.frame hq
    exact ⟨A, B, U, V, hg, hl, hu, hv, (hg.counts 4).odd_pair ho⟩
  rintro ⟨A, B, U, V, hf, hl, hu, hv, _⟩
  exact ⟨A, B, U, V, hf.family hq, hl, hu, hv⟩

end ConductorDescent.Motion
