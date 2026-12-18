module

public import ConductorDescent.Interval.TimeLengths
public import ConductorDescent.Interval.StrictCoverage
import ConductorDescent.Interval.AssemblyBags

/-!
# Cycle capacity below order twenty-seven

For least prime seven and order at most 26, every nonidentity corrected lag
has at most six cycles. At orders through 21 other than 20 the limit is four.
It is also four when a power coprime to seven puts all but at most four
entries on at most five labels.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k m q : ℕ} {X : Multiset ℂ} {L : List ℕ} {G : Type u}
    [Group G] [Fintype G] {A B : G → ℂ} {t : G}

theorem lag_packing (ko : Odd k) (least : 7 = k.minFac) (hi : Fintype.card G ≤ 26)
    (pair : (A, B) ∈ legendrePairs k G) (ne : t ≠ 1) :
    ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.sum = 2 * (Fintype.card G + 1) := by
  obtain ⟨L, h⟩ := lengths (corrected_cycles ko least
    (.inr (.inr ⟨by decide, by omega⟩)) pair ne)
  exact ⟨L, h, h.total.trans (corrected_length _ _ _)⟩

theorem reverse (h : Packing k (rowBag (correctedList A B t)) L) :
    Packing k (rowBag (correctedList B A t)) L := by
  rwa [Assembly.corrected, add_comm (products t B), ← Assembly.corrected]

theorem next (least : 7 = k.minFac) (qp : q.Prime) (qd : q ∣ k) : q = 7 ∨ 11 ≤ q := by
  have check : ∀ p : Fin 11, 7 ≤ p.val → p.val.Prime → p.val = 7 := by decide
  rcases lt_or_ge q 11 with lo | hi
  · exact .inl (check ⟨q, lo⟩ (least ▸ Nat.minFac_le_of_dvd qp.two_le qd) qp)
  exact .inr hi

private theorem jumps (h : Packing k X L) (least : 7 = k.minFac) :
    L.sum = 7 * L.length ∨ 7 * L.length + 4 ≤ L.sum := by
  induction h with
  | nil => simp
  | @cons q _ _ _ qp qd _ _ ih =>
    have := next least qp qd
    rw [List.sum_cons, List.length_cons]
    omega

omit [Group G] in
theorem six (ko : Odd k) (least : 7 = k.minFac) (h : Packing k X L)
    (hi : Fintype.card G ≤ 26) (size : L.sum = 2 * (Fintype.card G + 1)) :
    L.length ≤ 6 ∧ (Fintype.card G ≤ 21 → Fintype.card G ≠ 20 → L.length ≤ 4) ∧
      (L.length ≤ 4 ∨ L.length = 6) := by
  obtain ⟨_, ⟨i, e⟩, _⟩ := h.reserve ko least
  have := jumps h least
  exact ⟨by omega, by omega, by omega⟩

private theorem weight (ko : Odd k) (least : 7 = k.minFac) (nd : ¬ 7 ∣ m)
    (h : Packing k X L) {D : Finset ℂ} (small : D.card ≤ 5) :
    11 * L.length + 2 * mass m D X ≤ 3 * L.sum := by
  induction h with
  | nil => simp [mass, powerCount]
  | @cons q a _ _ qp qd ha _ ih =>
    rw [List.sum_cons, List.length_cons, mass_add]
    rcases next least qp qd with rfl | large
    · have := mass_cycle ko.pos.ne' ha qp qd nd D
      omega
    have top := mass_le m D (cycleBag q a)
    rw [card_cycleBag] at top
    omega

omit [Group G] in
theorem four (ko : Odd k) (least : 7 = k.minFac) (nd : ¬ 7 ∣ m)
    (h : Packing k X L) (cov : Cover m 5 4 X)
    (hi : Fintype.card G ≤ 26) (size : L.sum = 2 * (Fintype.card G + 1)) :
    L.length ≤ 4 := by
  obtain ⟨D, small, bound⟩ := cov
  rw [← h.total] at bound
  have := weight ko least nd h small
  have := (six ko least h hi size).2.2
  omega

end ConductorDescent.Interval.Strict
