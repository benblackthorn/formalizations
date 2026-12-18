module

public import ConductorDescent.Interval.LastSevenths
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.SmallNorm.PowerPartition

/-!
# The frequent seventh-root label of a row

A base multiplicity of two remains at every root. A single
label receives either eleven or thirteen further copies.
The sign decides the adjustment at one.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r s : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {X : Multiset ℂ}

/-- The signed population formula, with r corrections added and s removed. -/
structure Profile (A : G → ℂ) (d : ℂ) (q r s : ℕ) : Prop where
  row : IsRow 1001 A
  valid : IsLetter 7 d
  cases : (Fintype.card G = 24 ∧ q = 11 ∧ r = 1 ∧ s = 0) ∨
    (Fintype.card G = 26 ∧ q = 11 ∧ r = 0 ∧ s = 1) ∨
    (Fintype.card G = 26 ∧ q = 13 ∧ r = 1 ∧ s = 0)
  value : ∀ z, IsLetter 7 z →
    powerCount 143 z (rowBag A) + (if z = 1 then r else 0) =
      2 + (if z = d then q else 0) + (if z = 1 then s else 0)

private theorem population (hk : k ≠ 0) (qp : q.Prime) (dv : q ∣ 143)
    (parts : SmallNorm.Three k 7 7 q X) (letters : AllLetters 1001 X) :
    ∃ d, IsLetter 7 d ∧ ∀ z, IsLetter 7 z →
      powerCount 143 z X = 2 + (if z = d then q else 0) := by
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, rfl⟩ := parts
  have left := phase_letter (by decide : Nat.Prime 7) (letter_ne_zero hk ha)
    (fun z hz => letters z (Multiset.mem_add.mpr (.inl hz)))
  have mid := phase_letter (by decide : Nat.Prime 7) (letter_ne_zero hk hb)
    (fun z hz => letters z (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hz)))))
  have right := phase_letter qp (letter_ne_zero hk hc)
    (fun z hz => letters z (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr hz)))))
  refine ⟨_, projected right, fun z hz => ?_⟩
  rw [powerCount, Multiset.map_add, Multiset.map_add, project_seven left, project_seven mid,
    SmallNorm.cycle_repeat qp dv, Multiset.count_add, Multiset.count_add, seven_count hz,
    Multiset.count_replicate, ← add_assoc]
  by_cases h : z = c ^ 143
  · rw [ite_eq_left h, ite_eq_left h.symm]
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem profile (hk : k ≠ 0) (n : Fintype.card G = 24 ∨ Fintype.card G = 26)
    (l : Triple k q A) (row : IsRow 1001 A) : ∃ d r s, Profile A d q r s := by
  have := shape n l
  have dv : q ∣ 143 := by rcases show q = 11 ∨ q = 13 by omega with rfl | rfl <;> decide
  have unit (z : ℂ) : powerCount 143 z {1} = if z = 1 then 1 else 0 := by
    by_cases h : z = 1 <;> simp [powerCount, h]
  have all := letters_rowBag _ row
  rcases l.length with neg | pos
  · have parts := (l.minus neg).2
    rw [Assembly.completed, ← Multiset.singleton_add] at parts
    have valid : AllLetters 1001 ({1} + rowBag A) := by
      intro z hz
      rcases Multiset.mem_add.mp hz with h | h
      · exact (Multiset.mem_singleton.mp h).symm ▸ (show IsLetter 1001 1 from one_pow _)
      exact all z h
    obtain ⟨d, hd, eq⟩ := population hk l.prime dv parts valid
    refine ⟨d, 1, 0, row, hd, by omega, fun z hz => ?_⟩
    simpa only [powerCount_add, unit, add_comm, ite_self, add_zero, zero_add] using eq z hz
  obtain ⟨X, parts, eq⟩ := l.plus pos
  rw [eq] at all
  obtain ⟨d, hd, count⟩ := population hk l.prime dv parts
    (fun z hz => all z (Multiset.mem_add.mpr (.inr hz)))
  refine ⟨d, 0, 1, row, hd, by omega, fun z hz => ?_⟩
  rw [eq, powerCount_add, unit, count z hz, ite_self, add_zero, add_comm]

end ConductorDescent.Interval.Last
