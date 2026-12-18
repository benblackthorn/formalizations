module

public import ConductorDescent.Applications.PooledReading
public import ConductorDescent.Applications.PooledCases
import ConductorDescent.Applications.PlaneRead

/-!
# What the surviving row patterns specify

The prescribed list gives exactly the occupied labels. At a
repeated label there must be at least two slots. Shorter lists
without repetitions therefore impose support conditions alone.
-/

public section

namespace ConductorDescent.Pooled

/-- A row has the indicated support and the requested doubled labels. -/
@[expose]
def Shape (u : Word) (L : List ℕ) : Prop :=
  ∀ i : Fin 25, (i.val ∈ digits u ↔ i.val ∈ L) ∧
    (1 < L.count i.val → 1 < number u i.val)

/-- Negate each label on the row. -/
@[expose]
def opposite (u : Word) : Word := fun i => -u i

variable {u v : Word} {x L : List ℕ} {t r : ℕ}

private theorem Reading.correct (h : Reading u v x t) (hr : r < 2) {i : ℕ}
    (hi : i ∈ signed x) (hw : (wrong x r L i).testBit t ≠ true) :
    (i ∈ digits (row u v r) ↔ i ∈ L) ∧ (1 < L.count i → 1 < number (row u v r) i) := by
  rw [wrong] at hw
  by_cases hm : i ∈ L
  · rw [ite_eq_left hm, Nat.testBit_or, ne_eq, Bool.or_eq_true, bit_omit,
      and_iff_right h.valid] at hw
    have hp : i ∈ digits (row u v r) :=
      (h.present_bit hr hi).mp (by by_contra hn; exact hw (Or.inl hn))
    refine ⟨iff_of_true hp hm, fun he => ?_⟩
    rw [ite_eq_left he] at hw
    have hn : number (row u v r) i ≠ 1 := fun hn => hw (Or.inr ((h.once_bit hr hi).mpr hn))
    have := number_pos.mpr hp
    omega
  rw [ite_eq_right hm] at hw
  have hn : i ∉ digits (row u v r) := fun hn => hw ((h.present_bit hr hi).mpr hn)
  exact ⟨iff_of_false hn hm, by simp [List.count_eq_zero_of_not_mem hm]⟩

theorem Reading.direct_shape (h : Reading u v x t) (hr : r < 2) (hl : L ⊆ signed x)
    (hd : (direct x r L).testBit t = true) : Shape (row u v r) L := by
  intro i
  by_cases hi : i.val ∈ signed x
  · rw [direct, bit_omit] at hd
    exact h.correct hr hi (fun hw => hd.2 (Plane.union_iff.mpr ⟨_, hi, hw⟩))
  have hn : i.val ∉ digits (row u v r) := fun hm => hi (h.covers hm)
  have hm : i.val ∉ L := fun he => hi (hl he)
  exact ⟨iff_of_false hn hm, by simp [List.count_eq_zero_of_not_mem hm]⟩

private theorem reverse_count (hl : ∀ i ∈ L, i < 25) (i : Fin 25) :
    (reverseSigns L).count (-i).val = L.count i.val := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hl a List.mem_cons_self
    have he : ((25 - a) % 25 == (-i).val) = (a == i.val) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.val_neg]
      split <;> omega
    rw [reverseSigns, List.map_cons, List.count_cons, List.count_cons, he]
    exact congrArg (· + _) (ih fun j hj => hl j (List.mem_cons_of_mem a hj))

theorem Shape.opposite (h : Shape u (reverseSigns L)) (hl : ∀ i ∈ L, i < 25) :
    Shape (Pooled.opposite u) L := by
  intro i
  have he := h (-i)
  have hn : number (Pooled.opposite u) i.val = number u (-i).val := by
    simp only [number_val, Pooled.opposite, neg_eq_iff_eq_neg]
  rw [← number_pos, hn]
  rw [← number_pos, ← List.count_pos_iff, reverse_count hl] at he
  rw [← List.count_pos_iff]
  exact he

end ConductorDescent.Pooled
