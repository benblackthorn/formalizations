module

public import ConductorDescent.SmallNorm.FibreBases

/-!
# Reading a complete multiplicity from a word

Each symbol at the source site belongs to just one of the four
possible cosets. Adding the four selected blocks therefore gives
the exact counts for a given ratio, for all nine lags at once.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary Finset

variable {k m w l : ℕ} {H : ℕ → ℂ} {U : Fin 10 → ℂ} {q : ℂ}

/-- Uncorrected product multiplicities in one coset of the third roots. -/
@[expose]
noncomputable def ratios (U : Fin 10 → ℂ) (d : Bool) (q : ℂ) : Counts := fun j r =>
  ∑ i : Fin 10, if U i * star (U (move d i r.succ)) = q * root 3 ^ j then 1 else 0

private def portion (l i j x y : ℕ) : ℕ :=
  if slot l i < 12 ∧ address i (slot l i / 3) ((slot l i + j) % 3) = edgeCode x y then 1 else 0

private def contrib (d : Bool) (w l i j : ℕ) (r : Fin 9) : ℕ :=
  ∑ x : Fin 10, portion l i j (Time.digit w x.val) (Time.digit w (move d x r.succ).val)

private theorem part_eq (d : Bool) (sm : Small w) {i : ℕ} (hi : i < 4) (j : ℕ) :
    part (record d w) l i j = number 512 (contrib d w l i j) := by
  by_cases h : slot l i < 12
  · rw [part]
    simp only [h, ite_true, ← NatOps.add, ← NatOps.mod, ← NatOps.div]
    rw [block_eq d sm (by unfold address; omega)]
    congr 1
    funext r
    simp [tally, contrib, portion, h]
  simp [part, number, contrib, portion, h]

private theorem portion_eq (b : Bases k m H) (s : Selection m H q l)
    {x y j : ℕ} (hx : x < 3 * m) (hy : y < 3 * m) (hj : j < 3) (i : ℕ) :
    portion l i j x y = if i = x / 3 then
      if letter H x * star (letter H y) = q * root 3 ^ j then 1 else 0 else 0 := by
  by_cases h : i = x / 3
  · simp only [portion, h, points b s hx hy hj, ite_true]
  have no : ¬(slot l i < 12 ∧
      address i (slot l i / 3) ((slot l i + j) % 3) = edgeCode x y) := by
    have low := b.bound
    unfold edgeCode address
    omega
  simp only [portion, ite_eq_right no, ite_eq_right h]

theorem read_gather (d : Bool) (b : Bases k m H) (u : Spells m H U w)
    (s : Selection m H q l) : Reads (ratios U d q) (gather (record d w) l) := by
  constructor
  · intro j hj
    simp only [gather, ← NatOps.add]
    rw [part_eq d (u.small b) (by decide), part_eq d (u.small b) (by decide),
      part_eq d (u.small b) (by decide), part_eq d (u.small b) (by decide),
      number_add, number_add, number_add]
    congr 1
    funext r
    simp only [contrib, ← sum_add_distrib, ratios]
    apply sum_congr rfl
    intro i _
    obtain ⟨hx, ex⟩ := u i
    obtain ⟨hy, ey⟩ := u (move d i r.succ)
    rw [ex, ey]
    simp only [portion_eq b s hx hy hj]
    have low := b.bound
    have cases : Time.digit w i.val / 3 = 0 ∨ Time.digit w i.val / 3 = 1 ∨
        Time.digit w i.val / 3 = 2 ∨ Time.digit w i.val / 3 = 3 := by omega
    rcases cases with e | e | e | e <;> simp only [e] <;> simp
  intro j _ r
  rw [ratios, ← card_filter]
  exact (card_filter_le _ _).trans (by simp)

theorem read_loops (d : Bool) (b : Bases k m H) (u : Spells m H U w) :
    Reads (ratios U d 1) (loops (record d w)) := by
  have r := read_gather d b u (identity_selection b)
  exact ⟨fun j hj => (identity_gather _ j hj).symm.trans (r.represents _ hj), r.bound⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre
