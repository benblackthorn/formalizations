module

public import ConductorDescent.Interval.LabelsAngles
import ConductorDescent.Interval.LabelsThreeCross

/-!
# Three cycles have no outside labels

Testing complete collections of differences by a common two-colouring
bypasses lifting the triangle labels to integers. All nonconstant labels
would produce forbidden crossing counts at length three times the prime
minus one.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p j : ℕ} {G : Type u} [Fintype G] {W V : G → ℂ}
  {A : Marked k p (Fin 2) W} {B : Marked k p (Fin 2) V} {f : Label k → ZMod 2}

private theorem cases (A : Marked k p (Fin 2) W) (f : Label k → ZMod 2) (hp : 0 < p) :
    (chosen A f).card = 0 ∨ (chosen A f).card = p ∨ (chosen A f).card = 2 * p := by
  let m := univ.filter fun i => f (A.code i) ≠ 0
  have le : m.card ≤ 2 := by simpa using card_le_univ m
  rw [chosen_card A f hp]
  change m.card * p = 0 ∨ m.card * p = p ∨ m.card * p = 2 * p
  rcases show m.card = 0 ∨ m.card = 1 ∨ m.card = 2 by omega with h | h | h <;> simp [h]

private theorem positive (hp : 0 < p) (act : Active A.code f) : 0 < (chosen A f).card := by
  obtain ⟨i, hi⟩ := act
  rw [chosen_card A f hp]
  exact Nat.mul_pos (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩) hp

variable [Group G]

theorem no_three_cut (lo : 5 ≤ p) (n : Fintype.card G = 3 * p - 1)
    (h : Active A.code f ∨ Active B.code f)
    (dv : ∀ t, p ∣ cross (chosen A f) t + cross (chosen B f) t) : False := by
  have hp : 0 < p := by omega
  have x := cases A f hp
  have y := cases B f hp
  have u := h.imp (positive hp) (positive hp)
  rcases le_total (chosen A f).card (chosen B f).card with le | le
  · exact three_cross lo n x (y.resolve_left (by omega)) le dv
  exact three_cross lo n y (x.resolve_left (by omega)) le (fun t => by rw [add_comm]; exact dv t)

/-- With three slots per completed row and no prime below seven,
the uniform cycle splitting forces literal descent. -/
theorem three_descent (hk : k ≠ 0) (least : 7 ≤ k.minFac) (pp : p.Prime) (dv : p ∣ k)
    (n : Fintype.card G = 3 * p - 1) (l : IsRow k W) (r : IsRow k V)
    (x : SplitsIntoCycles 3 p (completedRow W)) (y : SplitsIntoCycles 3 p (completedRow V))
    (cycles : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t)) :
    IsRow p W ∧ IsRow p V := by
  obtain ⟨A⟩ := mark (j := 2) hk pp.ne_zero l x
  obtain ⟨B⟩ := mark (j := 2) hk pp.ne_zero r y
  have lo := least.trans (Nat.minFac_le_of_dvd pp.two_le dv)
  constructor
  · apply A.over_prime
    by_contra! nz
    obtain ⟨f, u, v, act⟩ := colour least nz B.code
    exact no_three_cut (by omega) n act (cross_dvd A B f pp (by omega) l r cycles u v)
  apply B.over_prime
  by_contra! nz
  obtain ⟨f, v, u, act⟩ := colour least nz A.code
  exact no_three_cut (by omega) n act.symm (cross_dvd A B f pp (by omega) l r cycles u v)

end ConductorDescent.Interval.Labels
