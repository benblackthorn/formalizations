module

public import ConductorDescent.Applications.UnpairedBlock
public import ConductorDescent.Applications.ChainReflection

/-!
# An unpaired double block cannot be the middle of the chain

The two positions of each color sum to that color's time
moment. As no negative or second-row contribution occurs, the
signed moment identity gives the same sum for all five colors.
The resulting reflection contradicts the two-product equation.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ} {L a r : ℕ} {u v w z : ℂ}

private theorem other_site {x : ZMod 29} (hc : occurrences A z = 2)
    (hx : A (Multiplicative.ofAdd x) = z) :
    A (Multiplicative.ofAdd (siteMoment A z - x)) = z := by
  let S := Finset.univ.filter fun i => A i = z
  obtain ⟨i, j, hn, he⟩ := Finset.card_eq_two.mp (show S.card = 2 from hc)
  have hi : A i = z := (Finset.mem_filter.mp (show i ∈ S by rw [he]; simp)).2
  have hj : A j = z := (Finset.mem_filter.mp (show j ∈ S by rw [he]; simp)).2
  have hm : siteMoment A z = i.toAdd + j.toAdd := by
    rw [siteMoment, ← Finset.sum_filter]
    change (∑ t ∈ S, t.toAdd) = _
    rw [he, Finset.sum_insert (by simpa), Finset.sum_singleton]
  have hs : Multiplicative.ofAdd x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hs
  rw [hm]
  rcases hs with rfl | rfl
  · exact (by simpa using hj)
  exact (by simpa using hi)

theorem Unpaired.reflection (h : Unpaired A B L v) (hs : SplitPair r A B)
    (hl : 5 ∣ L) (hp : (physicalBlock A L v).Nonempty)
    (hc : (physicalBlock A L v).card ≤ 10) :
    ∃ t, reflectedMask t (physicalBlock A L v) = physicalBlock A L v := by
  obtain ⟨x, hx⟩ := hp
  let X := Multiplicative.ofAdd x
  have he : A X ^ L = v := physical_mem.mp hx
  obtain ⟨hg, _, hf⟩ := h.fine hs hl hc he
  have hn (i) : A i ≠ 0 := norm_ne_zero_iff.mp (by rw [hs.1]; exact one_ne_zero)
  refine ⟨siteMoment A (A X),
    Finset.eq_of_subset_of_card_le ?_ (reflected_size _ _).symm.le⟩
  rintro i hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
  have hy' := physical_mem.mp hy
  obtain ⟨_, h₂, _⟩ := h.fine hs hl hc hy'
  rw [← hf] at hy
  have hm := hs.moment_balance (hn X) (hn _) hg (physical_mem.mp hy).symm
  rw [(h.moments he).2.2, (h.moments hy').2.2] at hm
  rw [hm, physical_mem, other_site h₂ rfl, hy']

theorem no_unpaired_chain (hp : (A, B) ∈ normalizedPairs (5 ^ (a + 1)) (CyclicTime 29))
    (hl : 5 ∣ L) (hz : z ≠ 1) (ha : blockBin A L z = {(u, v), (v, w)})
    (hb : blockBin B L z = ∅) (h : Unpaired A B L v) :
    10 < (physicalBlock A L v).card := by
  by_contra! hc
  have hs := split_of_normalized (r := 6) (by simp [CyclicTime, ZMod.card]) hp
  have hv := (chain_data hp hl hz ha hb).2.2.1
  obtain ⟨t, ht⟩ := h.reflection hs hl (Finset.card_pos.mp hv.1) hc
  exact (chain_reflection hp hl hz ha hb t).1 ht

end ConductorDescent
