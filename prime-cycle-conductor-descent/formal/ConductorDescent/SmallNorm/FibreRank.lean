module

public import ConductorDescent.SmallNorm.FibreRoutes

/-!
# Coverage of the partial matching lists

Check the four possible sources one at a time. Targets cannot
repeat, and a nonidentity difference has neither a loop nor a
pair of reverse edges. Some source is missing. The computed
rank has to recover the actual matching from the appropriate
prefix, which is the only property needed of the index tables.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

/-- The four slots use only permitted sources and targets. -/
@[expose]
def Allowed (m l : ℕ) : Prop :=
  (∀ i : Fin 4, slot l i.val < 12 →
    i.val < m ∧ slot l i.val / 3 < m ∧ slot l i.val / 3 ≠ i.val) ∧
  (∀ i j : Fin 4, slot l i.val < 12 → slot l j.val < 12 → i ≠ j →
    slot l i.val / 3 ≠ slot l j.val / 3 ∧
    (slot l i.val / 3 ≠ j.val ∨ slot l j.val / 3 ≠ i.val)) ∧
  ∃ i : Fin 4, slot l i.val = 12

/-- This test checks a proposed inverse index. -/
@[expose]
def Found (m l : ℕ) (forced : Bool) : Prop :=
  rank forced l < routeCount m forced ∧ route forced (rank forced l) = l

private def lowest (l : ℕ) := if
    (slot l 3 < 12 ∨ slot l 0 / 3 = 3 ∨ slot l 1 / 3 = 3 ∨ slot l 2 / 3 = 3)
  then 4 else if
    (slot l 2 < 12 ∨ slot l 0 / 3 = 2 ∨ slot l 1 / 3 = 2)
  then 3 else if slot l 1 < 12 ∨ slot l 0 / 3 = 1 then 2 else 1

private def check (a b c d : Fin 13) : Prop :=
  let l := a.val + 13 * (b.val + 13 * (c.val + 13 * d.val))
  Allowed 4 l → Found (lowest l) l false ∧ (slot l 0 = 3 → Found (lowest l) l true)

private instance allowedDec (m l : ℕ) : Decidable (Allowed m l) := by
  unfold Allowed
  infer_instance

private instance foundDec (m l : ℕ) (b : Bool) : Decidable (Found m l b) := by
  unfold Found
  infer_instance

private instance checkDec (a b c d : Fin 13) : Decidable (check a b c d) := by
  dsimp only [check]
  infer_instance

private theorem cover0 : ∀ b c d, check 0 b c d := by decide +kernel

private theorem cover1 : ∀ b c d, check 1 b c d := by decide +kernel

private theorem cover2 : ∀ b c d, check 2 b c d := by decide +kernel

private theorem cover3 : ∀ b c d, check 3 b c d := by decide +kernel

private theorem cover4 : ∀ b c d, check 4 b c d := by decide +kernel

private theorem cover5 : ∀ b c d, check 5 b c d := by decide +kernel

private theorem cover6 : ∀ b c d, check 6 b c d := by decide +kernel

private theorem cover7 : ∀ b c d, check 7 b c d := by decide +kernel

private theorem cover8 : ∀ b c d, check 8 b c d := by decide +kernel

private theorem cover9 : ∀ b c d, check 9 b c d := by decide +kernel

private theorem cover10 : ∀ b c d, check 10 b c d := by decide +kernel

private theorem cover11 : ∀ b c d, check 11 b c d := by decide +kernel

private theorem cover12 : ∀ b c d, check 12 b c d := by decide +kernel

private theorem covered : ∀ a b c d, check a b c d := by
  intro a
  fin_cases a
  · exact cover0
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
  · exact cover8
  · exact cover9
  · exact cover10
  · exact cover11
  · exact cover12

private theorem lower {m l : ℕ} (pos : 1 ≤ m) (h : Allowed m l) : lowest l ≤ m := by
  have a := h.1 0
  have b := h.1 1
  have c := h.1 2
  have d := h.1 3
  change slot l 0 < 12 → 0 < m ∧ slot l 0 / 3 < m ∧ _ at a
  change slot l 1 < 12 → 1 < m ∧ slot l 1 / 3 < m ∧ _ at b
  change slot l 2 < 12 → 2 < m ∧ slot l 2 / 3 < m ∧ _ at c
  change slot l 3 < 12 → 3 < m ∧ slot l 3 / 3 < m ∧ _ at d
  unfold lowest
  split_ifs <;> omega

theorem found {m l : ℕ} {forced : Bool} (pos : 1 ≤ m) (small : m ≤ 4) (bound : l < 13 ^ 4)
    (h : Allowed m l) (mark : forced = true → slot l 0 = 3) : Found m l forced := by
  have large : Allowed 4 l := by
    refine ⟨fun i hi => ?_, h.2⟩
    obtain ⟨a, b, c⟩ := h.1 i hi
    exact ⟨a.trans_le small, b.trans_le small, c⟩
  let a (i : ℕ) : Fin 13 := ⟨slot l i, Nat.mod_lt _ (by decide)⟩
  have eq : (a 0).val + 13 * ((a 1).val + 13 * ((a 2).val + 13 * (a 3).val)) = l := by
    simp only [a, slot, ← NatOps.div, ← NatOps.pow, ← NatOps.mod]
    norm_num at bound ⊢
    omega
  have test := covered (a 0) (a 1) (a 2) (a 3)
  unfold check at test
  rw [eq] at test
  have got : Found (lowest l) l forced := by
    cases forced
    · exact (test large).1
    exact (test large).2 (mark rfl)
  refine ⟨got.1.trans_le ?_, got.2⟩
  have le := lower pos h
  unfold routeCount
  split
  · unfold anchoredCount
    split_ifs <;> omega
  unfold freeCount
  split_ifs <;> omega

end ConductorDescent.SmallNorm.Time.Ten.Fibre
