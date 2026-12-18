module

public import ConductorDescent.Applications.PentagonPatterns

/-!
# Records at the initial resolution

A single time column is the stock of the row. Its list
of four free labels determines the multiplicities and the
initial activity bit. Both initial histories are empty.
-/

public section

namespace ConductorDescent.Pentagon.Grid

open Binary


/-- Physical multiplicity, with the zero correction removed. -/
@[expose]
def copies (q : ℕ) (l : List ℕ) (d : ℕ) :=
  (l.count (d%q) + mark (d%q)) - mark d

/-- A row with a nonzero free label may serve as the active row. -/
@[expose]
def indicator (l : List ℕ) : ℕ := if l = [0,0,0,0] then 0 else 1

/-- Initial record of the four free labels. -/
@[expose]
def initial (q : ℕ) (l : List ℕ) :=
  record (1*(5*q)*3) 0 (pack 3 (copies q l) (5*q)) 0 0 (indicator l)

/-- All initial records in label order. -/
@[expose]
def inputs (q : ℕ) := (patterns q).map (initial q)

variable {q : ℕ} [NeZero q] {s : Stock q} {l : List ℕ}

omit [NeZero q] in
private theorem marked {d : ℕ} (hd : d < 5*q) :
    mark (d : Digit q) = mark d := by
  have he : (↑d : Digit q) = 0 ↔ d = 0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hd]
  simp only [mark, he]

private theorem lower_label (q d : ℕ) :
    5 * (↑d : Digit q) = 5 * (↑(d%q) : Digit q) := by
  have hh := first_digit q (d/q) (d%q)
  rwa [Nat.mul_comm (d/q) q, Nat.div_add_mod] at hh

theorem inventory (h : Entire s) (hl : ∀ d < q, l.count d = s d) {d : ℕ} (hd : d < 5*q) :
    copies q l d = s d := by
  have ht := Nat.mod_lt d (NeZero.pos q)
  have hh := h _ _ (lower_label q d)
  rw [marked hd, marked (show d%q < 5*q by omega)] at hh
  rw [copies, hl _ ht, ← hh, Nat.add_sub_cancel]

private theorem nontrivial (h : Entire s) (hl : ∀ d < q, l.count d = s d) (hn : ¬ Plain s) :
    indicator l = 1 := by
  rw [indicator, ite_eq_right]
  intro he
  subst l
  apply hn
  intro d hd
  rw [← ZMod.natCast_zmod_val d, lower_label]
  by_cases hz : d.val%q = 0
  · rw [hz, Nat.cast_zero, mul_zero]
  have hh := inventory h hl (ZMod.val_lt d)
  rw [ZMod.natCast_zmod_val] at hh
  have ht : (0 : ℕ) ≠ d.val%q := Ne.symm hz
  simp [copies, mark, hz, ht] at hh
  omega

omit [NeZero q] in
private theorem copies_small (q : ℕ) (hl : l.length = 4) (d : ℕ) : copies q l d < 2^3 := by
  have he : l.count (d%q) ≤ l.length := List.count_le_length
  unfold copies mark
  split_ifs <;> omega

theorem first_record {F : Frame q 2} (hf : Sized F) (h : Entire (stock F)) :
    ∃ r ∈ inputs q, Displays r (parent (m := 1) F) ∧
      (¬ Plain (stock F) → piece r (1*(5*q)*3) 1 = 1) := by
  obtain ⟨l, hm, hl, hc⟩ := free_labels h (stock_mass hf)
  have hb : pack 3 (copies q l) (5*q) < 2^(1*(5*q)*3) := by
    rw [Nat.one_mul]
    exact pack_lt (by decide) fun i _ => copies_small q hl i
  refine ⟨initial q l, List.mem_map.mpr ⟨l, hm, rfl⟩, ?_, ?_⟩
  · apply Displays.recorded _ hb
    intro j hj d hd
    rw [show j = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.cast_zero, single_parent,
      cell, piece_pack (by decide) (fun i _ => copies_small q hl i) hd, inventory h hc hd]
  intro hn
  rw [initial, nontrivial h hc hn]
  exact (record_fields (past := 0) hb (by decide : 0 < 2^0)
    (by decide : 0 < 2^0) (by decide : 1 < 2^1)).2.2

theorem all_inputs {F G : Frame q 2} {turn : Prop} {extra : Stock q → Stock q → Prop}
    (h : First turn extra F G) :
    Partners 0 (inputs q) (parent (m := 1) F) (parent (m := 1) G) := by
  obtain ⟨r, hr, hr', ha⟩ := first_record h.matched.left.size h.initial.left
  obtain ⟨t, ht, ht', hb⟩ := first_record h.matched.right.size h.initial.right
  refine ⟨r, hr, t, ht, hr', ht', by simp [piece, Nat.mod_one],
    by simp [piece, Nat.mod_one], ?_⟩
  by_cases hs : Plain (stock F)
  · exact Or.inr (hb fun hh => h.initial.impure ⟨hs, hh⟩)
  exact Or.inl (ha hs)

end ConductorDescent.Pentagon.Grid
