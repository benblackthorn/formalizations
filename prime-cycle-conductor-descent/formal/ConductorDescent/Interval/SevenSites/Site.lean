module

public import ConductorDescent.Statements.HeightData

/-!
# Heights of genuine sites
-/

public section

namespace ConductorDescent.Interval.SevenSites

universe u

variable {G : Type u} {W : G → ℂ} {u : G → ℤ} {p : ℕ} {a : Fin 3 → ℤ}

theorem at_slot (h : CycleHeights p W u a) (i : Fin 3) : ∃ x : G, u x = a i := by
  obtain ⟨e, mark, he⟩ := h
  let y : ↥(roots p) := ⟨1, one_pow _⟩
  have hx := (he (some i) y).2
  cases h : e (some i, y) with
  | none =>
    rw [← h, e.symm_apply_apply] at mark
    contradiction
  | some x =>
    rw [h] at hx
    exact ⟨x, hx⟩

theorem at_place (h : CycleHeights p W u a) (x : G) : ∃ i : Option (Fin 3), u x = i.elim 0 a := by
  obtain ⟨e, _, he⟩ := h
  obtain ⟨⟨i,z⟩,h⟩ := e.surjective (some x)
  have hx := (he i z).2
  rw [h] at hx
  exact ⟨i, hx⟩

theorem zero_of_all_powers {x : ℤ} (lo : 2 ≤ p) (h : ∀ m : ℕ, ((p^m : ℕ) : ℤ) ∣ x) :
    x = 0 := by
  by_contra ne
  have dv : p^x.natAbs ∣ x.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ne)
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left lo _)) dv

end ConductorDescent.Interval.SevenSites
