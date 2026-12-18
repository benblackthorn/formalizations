module

public import ConductorDescent.Applications.DoubleReflection

/-!
# The row containing an unpaired middle uses at most four blocks

Such a middle block has at least fifteen sites, since it is
unmarked. Each other block has at least four. Even the first
four additional blocks would exceed twenty-nine sites.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ} {L a : ℕ} {u v w z : ℂ}

private theorem all_sites (A : CyclicTime 29 → ℂ) (L : ℕ) :
    ∑ u ∈ rowLabels L A, (physicalBlock A L u).card = 29 := by
  have hm : Set.MapsTo (fun x : ZMod 29 => A (Multiplicative.ofAdd x) ^ L)
      ↑(Finset.univ : Finset (ZMod 29)) ↑(rowLabels L A) :=
    fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he := Finset.card_eq_sum_card_fiberwise hm
  rw [Finset.card_univ, ZMod.card] at he
  exact he.symm

theorem unpaired_chain_support
    (hp : (A, B) ∈ normalizedPairs (5 ^ (a + 1)) (CyclicTime 29))
    (hl : 5 ∣ L) (hz : z ≠ 1) (ha : blockBin A L z = {(u, v), (v, w)})
    (hb : blockBin B L z = ∅) (h : Unpaired A B L v) : (rowLabels L A).card ≤ 4 := by
  have hs := split_of_normalized (r := 6) (by simp [CyclicTime, ZMod.card]) hp
  have hv := (chain_data hp hl hz ha hb).2.2.1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hv.1
  have hx' := physical_mem.mp hx
  have hm : v ∈ rowLabels L A := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hx'⟩
  have h₁ := no_unpaired_chain hp hl hz ha hb h
  have h₂ := hv.2.2
  have he := all_sites A L
  rw [← Finset.add_sum_erase _ _ hm] at he
  have ht : ∑ _u ∈ (rowLabels L A).erase v, 4 ≤
      ∑ u ∈ (rowLabels L A).erase v, (physicalBlock A L u).card := by
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have hw := label_size hs.2.2.1 hl ⟨i.toAdd, physical_mem.mpr hi⟩
      ⟨Multiplicative.ofAdd x, by rw [hx']; exact hne.symm⟩
    obtain ⟨_, _, _⟩ := hw
    omega
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hm] at ht
  omega

end ConductorDescent
