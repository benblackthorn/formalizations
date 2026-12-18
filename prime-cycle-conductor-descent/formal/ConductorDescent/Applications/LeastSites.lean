module

public import ConductorDescent.Applications.MotionFrame

/-!
# Minimizing the number of moving sites

Count physical sites of nonzero height in both rows. A minimal
frame first minimizes this positive count over all fifth-root
anchors, and then minimizes the common height bound.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

/-- Sites in a row that have nonzero height. -/
@[expose]
def support (U : Heights) : Finset (CyclicTime 29) :=
  Finset.univ.filter fun i => U i ≠ 0

/-- Number of moving sites on the two rows together. -/
@[expose]
def mass (U V : Heights) : ℕ := (support U).card + (support V).card

/-- The mass occurs at the indicated height bound. -/
@[expose]
def Realized (m r : ℕ) : Prop :=
  ∃ A B U V, Frame A B U V 5 ∧ Limited U V r ∧ mass U V = m

/-- First minimize positive mass, then height. -/
structure Least (U V : Heights) (r : ℕ) : Prop where
  moving : 0 < mass U V
  limited : Limited U V r
  fewest : ∀ m s, 0 < m → Realized m s → mass U V ≤ m
  smallest : ∀ s, Realized (mass U V) s → r ≤ s

variable {A B : CyclicTime 29 → ℂ} {U V X Y : Heights}
    {i : CyclicTime 29} {r : ℕ}

theorem mem_support : i ∈ support U ↔ U i ≠ 0 := by simp [support]

theorem positive : 0 < mass U V ↔ (∃ i, U i ≠ 0) ∨ ∃ i, V i ≠ 0 := by
  simp only [mass, Nat.add_pos_iff_pos_or_pos, Finset.card_pos, Finset.Nonempty, mem_support]

theorem active_mass (ha : Active U) : 0 < mass U V := by
  obtain ⟨i, hi⟩ := ha
  exact positive.mpr (.inl ⟨i, fun h => hi (h.symm ▸ dvd_zero _)⟩)

theorem support_le (hh : ∀ i, U i = 0 → X i = 0) : support X ⊆ support U :=
  fun i hi => mem_support.mpr (mt (hh i) (mem_support.mp hi))

theorem mass_le (hx : ∀ i, U i = 0 → X i = 0) (hy : ∀ i, V i = 0 → Y i = 0) :
    mass X Y ≤ mass U V :=
  Nat.add_le_add (Finset.card_le_card (support_le hx)) (Finset.card_le_card (support_le hy))

theorem Least.transfer (h : Least U V r) (he : mass X Y = mass U V)
    (hl : Limited X Y r) : Least X Y r := by
  refine ⟨he.symm ▸ h.moving, hl, fun m s hm hr => ?_, fun s hs => ?_⟩
  · rw [he]
    exact h.fewest m s hm hr
  rw [he] at hs
  exact h.smallest s hs

theorem Least.swap (h : Least U V r) : Least V U r :=
  h.transfer (Nat.add_comm _ _) h.limited.symm

theorem Least.lower (h : Least U V r) {s : ℕ}
    (hf : Frame A B X Y 5) (hp : 0 < mass X Y)
    (hm : mass X Y ≤ mass U V) (hl : Limited X Y s) : r ≤ s := by
  have hx : Realized (mass X Y) s := ⟨A, B, X, Y, hf, hl, rfl⟩
  have he := le_antisymm hm (h.fewest _ _ hp hx)
  exact h.smallest s (by rwa [he] at hx)

theorem least {m s : ℕ} (hp : 0 < m) (hr : Realized m s) :
    ∃ A B U V r, Frame A B U V 5 ∧ Least U V r := by
  classical
  have hm : ∃ n, 0 < n ∧ ∃ l, Realized n l := ⟨m, hp, s, hr⟩
  obtain ⟨hh, h⟩ := Nat.find_spec hm
  obtain ⟨A, B, U, V, hf, hl, he⟩ := Nat.find_spec h
  refine ⟨A, B, U, V, Nat.find h, hf, ?_, hl, ?_, ?_⟩
  · rwa [he]
  · intro n l hn hn'
    rw [he]
    exact Nat.find_min' hm ⟨hn, l, hn'⟩
  intro l hl'
  rw [he] at hl'
  exact Nat.find_min' h hl'

end ConductorDescent.MinimalMotion
