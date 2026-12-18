module

public import ConductorDescent.Census24.PositiveChosen

/-!
# Assigning six slots to two finer columns

At the last refinement a column of size six splits into
two columns of size three. Order the six slots by digit,
putting the later child first when a digit is repeated.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Binary

/-- Multiplicities of six labels packed as 25 base-eight digits. -/
@[expose]
def encode (u : Digit 5 → ℕ) := pack 3 (fun i => u i) 25

/-- The ordered labels recovered from the digit counts. -/
@[expose]
def labels (x : ℕ) := (List.range 25).flatMap fun d => List.replicate (Grid.cell x d) d

/-- The assignments of these slots to the two children. -/
@[expose]
def slots (f g : Digit 5 → ℕ) :=
  Positive.arrange (List.range 25) (fun i => f i) (fun i => g i)

variable {f g : Digit 5 → ℕ}

private theorem content (f : Digit 5 → ℕ) :
    ((List.range 25).map fun i : ℕ => f i).sum = ∑ d, f d := by
  rw [Grid.cyclic_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem slots_size (hf : ∑ d, f d = 3) (hg : ∑ d, g d = 3) : (slots f g).length = 6 := by
  simp only [slots, Positive.arrange, List.length_flatMap, List.length_append,
    List.length_replicate, List.sum_map_add, content, hf, hg]

theorem slots_count (hf : ∑ d, f d = 3) (g : Digit 5 → ℕ) :
    (slots f g).countP Prod.snd = 3 := by
  rw [slots, Positive.arrange_count, content, hf]

private theorem small (hf : ∑ d, f d = 3) (d : Digit 5) : f d ≤ 3 := by
  rw [← hf]
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)

theorem slots_labels (hf : ∑ d, f d = 3) (hg : ∑ d, g d = 3) :
    (slots f g).map Prod.fst = labels (encode (f+g)) := by
  have hh (i : ℕ) (_ : i < 25) : (f+g) (↑i : Digit 5) < 2^3 := by
    rw [Pi.add_apply]
    have ha := small hf i
    have hb := small hg i
    omega
  rw [slots, Positive.arrange_letters, labels]
  refine List.flatMap_congr fun i hi => ?_
  rw [Grid.cell, encode, piece_pack (by decide) hh (List.mem_range.mp hi),
    Pi.add_apply, Nat.add_comm]

theorem slots_at (f g : Digit 5 → ℕ) (b : Bool) (d : Digit 5) :
    (slots f g).countP (fun p => p.1 == d.val && p.2 == b) =
      if b then f d else g d := by
  rw [slots, Positive.arrange_load List.nodup_range (List.mem_range.mpr (ZMod.val_lt d)),
    ZMod.natCast_zmod_val]

theorem labels_small {x i : ℕ} (h : i < (labels x).length) :
    (labels x).getD i 0 < 25 := by
  have hm : (labels x).getD i 0 ∈ labels x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp hm
  rw [(List.mem_replicate.mp he).2]
  exact List.mem_range.mp hd

end ConductorDescent.Pentagon.Eighth
