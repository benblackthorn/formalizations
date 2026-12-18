module

import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.UnequalMasks
import ConductorDescent.Applications.TwinChoices

/-!
# All choices of the common sites

The running count before a free site gives its address
in the list of available sites. Read the corresponding
subset bit there.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples
open Twin (active_size active_mem walk_count spread_bit)

variable {a w p o n k i : ℕ} {G : Part}

theorem cut_read (hp : p < w) (a : ℕ) (f : ℕ → ℕ) :
    read (cut a w f) p = read f (a + p) := by
  ext j
  rw [mem_read, mem_read, cut, OddCatalog.small_eq, Nat.testBit_and,
    Nat.testBit_shiftRight, mask_bit hp, Bool.and_true]

theorem free_read (hp : p < w) (a : ℕ) :
    read (freeSites a w) p =
      (read anchor (a + p) ∪ read up (a + p) ∪ read down (a + p))ᶜ := by
  rw [← cut_read hp a anchor, ← cut_read hp a up, ← cut_read hp a down]
  ext j
  simp only [mem_read, freeSites, OddCatalog.small_eq, Nat.testBit_xor, mask_bit hp,
    Nat.testBit_or, Finset.mem_compl, Finset.mem_union, Bool.true_xor, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Bool.or_eq_true, not_or]

/-- Read a fixed-size subset in the order of the available sites. -/
@[expose]
def selection (w n k : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := OddCatalog.small (fun j =>
  let h := Solo.weightCard n k
  let y := Plane.anyBit (fun u =>
    repeatBits w h (OddCatalog.walk 30 x (fun _ => 1) j u) &&& Twin.spread w n k u) n
  repeatBits w h (x j) &&& y) i

variable {s : ℕ → ℕ}

private theorem selected (hp : p < w) (hw : w ≤ OddCatalog.width) (hn : n < 30)
    (ho : o < Solo.weightCard n k) (hi : i < 29)
    (hc : Solo.count (maskColumn s p) i < n) :
    (Plane.anyBit (fun u =>
      repeatBits w (Solo.weightCard n k) (OddCatalog.walk 30 s (fun _ => 1) i u)
        &&& Twin.spread w n k u) n).testBit (o * w + p) =
      (Solo.chooseMask n k (Solo.count (maskColumn s p) i)).testBit o := by
  rw [Bool.eq_iff_iff, Plane.anyBit_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    rw [Nat.testBit_and, Bool.and_eq_true, repeat_bit hp ho, spread_bit hp,
      walk_count (hp.trans_le hw) hi (hu.trans hn)] at he
    rw [he.1]
    exact he.2
  intro he
  refine ⟨_, hc, ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, repeat_bit hp ho, spread_bit hp,
    walk_count (hp.trans_le hw) hi (hc.trans hn)]
  exact ⟨rfl, he⟩

theorem choose_subset (hp : p < w) (hw : w ≤ OddCatalog.width)
    (hf : (read s p).card = n) (hg : G.card = k)
    (hs : G ⊆ read s p) :
    ∃ o < Solo.weightCard n k, read (selection w n k s) (o * w + p) = G := by
  let x (j : ℕ) := decide ((j : ZMod 29) ∈ G)
  have he : Solo.count x 29 = k := by
    rw [Solo.count_sum, OddCatalog.sum_sites, ← hg]
    have ht (j : ZMod 29) : (x j.val).toNat = if j ∈ G then 1 else 0 := by
      by_cases hj : j ∈ G <;> simp [x, hj]
    simp only [ht, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  have ha (i) (hi : i < 29) (hx : x i = true) : maskColumn s p i = true :=
    (active_mem _ _ hi).mpr (hs (of_decide_eq_true hx))
  have hn : n < 30 := by
    have h := (read s p).card_le_univ
    rw [hf, ZMod.card] at h
    omega
  have hh := Solo.coverage ha
  rw [active_size, hf, he] at hh
  obtain ⟨o, ho, ht⟩ := hh
  refine ⟨o, ho, ?_⟩
  ext j
  rw [mem_read, selection, OddCatalog.small_eq, Nat.testBit_and, repeat_bit hp ho]
  have hx : x j.val = true ↔ j ∈ G := by simp [x]
  rw [← hx]
  cases hm : maskColumn s p j.val
  · have hu := mt (ha _ j.val_lt) (Bool.eq_false_iff.mp hm)
    rw [show (s j.val).testBit p = false from hm, Bool.false_and]
    exact iff_of_false Bool.false_ne_true hu
  have hc := Solo.index_lt j.val_lt hm
  rw [active_size, hf] at hc
  rw [show (s j.val).testBit p = true from hm, Bool.true_and,
    selected hp hw hn ho j.val_lt hc, ht _ j.val_lt hm]

theorem choose_common (hp : p < w) (hw : w ≤ OddCatalog.width)
    (hf : (read (freeSites a w) p).card = n) (hg : G.card = k)
    (hs : G ⊆ read (freeSites a w) p) :
    ∃ o < Solo.weightCard n k, read (common a w n k) (o * w + p) = G := by
  exact choose_subset hp hw hf hg hs

end ConductorDescent.Unequal
