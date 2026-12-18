module

public import ConductorDescent.Census24.OddFibres
import ConductorDescent.Applications.PentagonPatterns

/-!
# The four unmarked slots

Use labels in the additive group of residues. With the mark
adjoined, positive multiplicity is equivalent to occurrence
on a physical site, including at label zero.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ}

/-- The unmarked labels, with repetitions. -/
abbrev Slots (q : ℕ) := List (ZMod q)

/-- A letter inventory in terms of its four free pentagons. -/
structure Listed (u : Word q) (xs : Slots q) : Prop where
  length : xs.length = 4
  count : ∀ x : ZMod q, xs.count x = number u x.val

variable [NeZero q] {u : Word q} {xs : Slots q} {x : ZMod q}

theorem listed (h : Complete u) : ∃ xs, Listed u xs := by
  have hs : ∑ d, number u d = 24 := by
    rw [← inventory_columns (m := 2)]
    exact Grid.stock_mass (column_count (by decide) _)
  obtain ⟨l,hm,hl,hc⟩ := Grid.free_labels h hs
  have ht (a : ℕ) (ha : a ∈ l) : a < q := by
    simp only [Grid.patterns, List.mem_flatMap, List.mem_range] at hm
    obtain ⟨b,hb,c,hd,d,he,e,hf,hw⟩ := hm
    split at hw
    · simp only [List.mem_singleton] at hw
      subst l
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> assumption
    simp at hw
  refine ⟨l.map (Nat.cast (R := ZMod q)), by simpa using hl, fun x => ?_⟩
  rw [← hc x.val (ZMod.val_lt x), List.count_eq_countP, List.countP_map, List.count_eq_countP]
  refine List.countP_congr fun a ha => ?_
  simp only [Function.comp_apply, beq_iff_eq]
  rw [← (ZMod.val_injective q).eq_iff, ZMod.val_natCast_of_lt (ht a ha)]

theorem Listed.card (h : Listed u xs) (hq : q.Coprime 5) (hu : Complete u) (x : ZMod q) :
    (sites u x).card + mark x = 5 * ((0::xs).count x) := by
  rw [count_sites hq hu]
  simp only [List.count_cons, h.count, beq_iff_eq, mark, eq_comm (a := x)]

theorem Listed.covers (h : Listed u xs) (hq : q.Coprime 5) (hu : Complete u) :
    x ∈ 0::xs ↔ (sites u x).Nonempty := by
  have hc := h.card hq hu x
  rw [← List.count_pos_iff, ← card_pos]
  unfold mark at hc
  split at hc <;> omega

theorem Listed.contains (h : Listed u xs) (hq : q.Coprime 5) (hu : Complete u) (i : ZMod 24) :
    label q (u i) ∈ 0::xs :=
  (h.covers hq hu).mpr ⟨i, mem_sites.mpr rfl⟩

theorem Listed.pure (h : Listed u xs) (hq : q.Coprime 5) (hu : Complete u) :
    Pentagon.Pure u ↔ ∀ x ∈ xs, x = 0 := by
  constructor
  · intro hp a ha
    obtain ⟨i,hi⟩ := (h.covers hq hu).mp (List.mem_cons_of_mem 0 ha)
    exact (mem_sites.mp hi).symm.trans (label_zero.mp (hp i))
  intro hp i
  refine label_zero.mpr ?_
  exact (List.mem_cons.mp (h.contains hq hu i)).elim id (hp _)

end ConductorDescent.Census24.OddLabels
