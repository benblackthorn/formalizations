module

public import ConductorDescent.Applications.NativeRows
import Mathlib.Data.Finset.Powerset

/-!
# Counting all words with prescribed digit multiplicities

First choose the positions of the first digit, then continue on the
remaining sites. Only an upper bound is needed for coverage, so the
argument applies to any finite set of the prescribed words.
-/

public section

namespace ConductorDescent.Nineteen

/-- Number of choices when filling the digit classes in order. -/
@[expose]
def fills (count : ZMod 5 → ℕ) : List (ZMod 5) → ℕ
  | [] => 1
  | d :: ds => ((ds.map count).sum + count d).choose (count d) * fills count ds

theorem count_words (count : ZMod 5 → ℕ) (ds : List (ZMod 5)) (hd : ds.Nodup)
    (Y : Finset (ZMod 19)) (hn : Y.card = (ds.map count).sum)
    (S : Finset Word)
    (hS : ∀ u ∈ S, ∀ d ∈ ds, sites u d ⊆ Y ∧ (sites u d).card = count d)
    (hY : ∀ u ∈ S, ∀ v ∈ S, ∀ i ∉ Y, u i = v i) :
    S.card ≤ fills count ds := by
  induction ds generalizing Y S with
  | nil =>
    have he : Y = ∅ := Finset.card_eq_zero.mp hn
    exact Finset.card_le_one.mpr fun u hu v hv => funext fun i =>
      hY u hu v hv i (by simp [he])
  | cons d ds ih =>
    obtain ⟨hnd, hds⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons] at hn
    have hm : (S : Set Word).MapsTo (fun u => sites u d) (Y.powersetCard (count d)) := by
      intro u hu
      exact Finset.mem_powersetCard.mpr (hS u hu d (by simp))
    rw [Finset.card_eq_sum_card_fiberwise hm]
    calc
      _ ≤ ∑ _ ∈ Y.powersetCard (count d), fills count ds := by
        apply Finset.sum_le_sum
        intro Z hZ
        obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hZ
        apply ih hds (Y \ Z)
        · rw [Finset.card_sdiff_of_subset hsub, hn, hc, Nat.add_sub_cancel_left]
        · intro u hu b hb
          obtain ⟨hum, hud⟩ := Finset.mem_filter.mp hu
          obtain ⟨huY, hub⟩ := hS u hum b (List.mem_cons_of_mem _ hb)
          refine ⟨fun i hi => Finset.mem_sdiff.mpr ⟨huY hi, ?_⟩, hub⟩
          intro hit
          rw [← hud] at hit
          exact hnd (((site_iff.mp hi).symm.trans (site_iff.mp hit)) ▸ hb)
        · intro u hu v hv i hi
          obtain ⟨hum, hud⟩ := Finset.mem_filter.mp hu
          obtain ⟨hvm, hvd⟩ := Finset.mem_filter.mp hv
          by_cases hy : i ∈ Y
          · have hz : i ∈ Z := by simpa [hy] using hi
            exact (site_iff.mp (hud.symm ▸ hz : i ∈ sites u d)).trans
              (site_iff.mp (hvd.symm ▸ hz : i ∈ sites v d)).symm
          exact hY u hum v hvm i hy
      _ = _ := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hn, Nat.add_comm,
          fills]

theorem flat_bound (S : Finset Word) (hs : ∀ u ∈ S, Flat u) :
    S.card ≤ 3216213000 * 19 := by
  let count := fun d : ZMod 5 => if d = 0 then 3 else 4
  let ds : List (ZMod 5) := [0, 1, 2, 3, 4]
  have he : fills count ds = 3216213000 * 19 := by decide +kernel
  rw [← he]
  apply count_words count ds (by decide) Finset.univ
  · rw [Finset.card_univ, ZMod.card]
    decide
  · intro u hu d _
    refine ⟨Finset.subset_univ _, ?_⟩
    have h := hs u hu d
    unfold count
    by_cases hd : d = 0 <;> simp [hd] at h ⊢ <;> omega
  · simp

end ConductorDescent.Nineteen
