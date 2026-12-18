module

public import ConductorDescent.Interval.Small.EdgeMass
import ConductorDescent.Interval.Small.Twenty

/-!
# One cut and one edge leave five placements of the two marks
-/

public section

namespace ConductorDescent.Interval.Small.Signs

private theorem patterns : ∀ u v w x y z : ZMod 2, (u ≠ 0 ∨ v ≠ 0) →
    w = u - v → z ≠ x - y → ¬ (x = 1 ∧ y = 1 ∧ z = 1) → (u = v ↔ x = y) →
    (u = 1 ∧ v = 1 ∧ w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    ((u = 1 ∧ v = 0 ∧ w = 1 ∨ u = 0 ∧ v = 1 ∧ w = 1) ∧
      (x = 1 ∧ y = 0 ∧ z = 0 ∨ x = 0 ∧ y = 1 ∧ z = 0)) := by
  intro u v w x y z act cut miss step same
  subst w
  have val : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases val u with rfl | rfl <;> rcases val v with rfl | rfl <;>
    rcases val x with rfl | rfl <;> rcases val y with rfl | rfl <;>
    rcases val z with rfl | rfl <;>
    simp [ZMod.neg_eq_self_mod_two] at act miss step same ⊢

private theorem pair {a b c d e f p q : ℤ}
    (l : a + (b + c) = 0) (r : d + (e + f) = 0)
    (tot : a ^ 2 + (b ^ 2 + c ^ 2) + (d ^ 2 + (e ^ 2 + f ^ 2)) = 20)
    (pa : a % 2 = 0) (pb : b % 2 = 1) (pc : c % 2 = 1)
    (pd : d % 2 = 0) (pe : e % 2 = 1) (pf : f % 2 = 1)
    (dv : 5 ∣ p + q) :
    ¬ ((p = a*b + a*c ∧ q = e*f) ∨
      ((p = a*b + b*c ∨ p = a*c + b*c) ∧ (q = d*e ∨ q = d*f))) := by
  have h : p = a*b + a*c → p = -(a ^ 2) := by
    intro eq; nlinarith [congrArg (fun v : ℤ => a * v) l]
  have i : p = a*b + b*c → p = -(b ^ 2) := by
    intro eq; nlinarith [congrArg (fun v : ℤ => b * v) l]
  have j : p = a*c + b*c → p = -(c ^ 2) := by
    intro eq; nlinarith [congrArg (fun v : ℤ => c * v) l]
  rintro (⟨p1, q1⟩ | ⟨p1 | p1, q1 | q1⟩)
  · rw [h p1, q1, add_comm, ← sub_eq_add_neg] at dv
    exact twenty (a := b) (c := c) (e := d) (by omega) (by omega) (by omega)
      (by omega) (.inr ⟨pe, pf⟩) dv
  · rw [i p1, q1, add_comm, ← sub_eq_add_neg] at dv
    exact twenty (a := a) (c := c) (e := f) (by omega) (by omega) (by omega)
      (by omega) (.inl (by omega)) dv
  · rw [i p1, q1, add_comm, ← sub_eq_add_neg] at dv
    exact twenty (a := a) (c := c) (e := e) (by omega) (by omega) (by omega)
      (by omega) (.inl (by omega)) dv
  · rw [j p1, q1, add_comm, ← sub_eq_add_neg] at dv
    exact twenty (a := a) (c := b) (e := f) (by omega) (by omega) (by omega)
      (by omega) (.inl (by omega)) dv
  rw [j p1, q1, add_comm, ← sub_eq_add_neg] at dv
  exact twenty (a := a) (c := b) (e := e) (by omega) (by omega) (by omega)
    (by omega) (.inl (by omega)) dv

theorem no_weights {u v w x y z : ZMod 2} {a b c d e f : ℤ}
    (l : a + (b + c) = 0) (r : d + (e + f) = 0)
    (tot : a ^ 2 + (b ^ 2 + c ^ 2) + (d ^ 2 + (e ^ 2 + f ^ 2)) = 20)
    (pa : a % 2 = 0) (pb : b % 2 = 1) (pc : c % 2 = 1)
    (pd : d % 2 = 0) (pe : e % 2 = 1) (pf : f % 2 = 1)
    (active : u ≠ 0 ∨ v ≠ 0) (cut : w = u - v) (miss : z ≠ x - y)
    (step : ¬ (x = 1 ∧ y = 1 ∧ z = 1)) (same : u = v ↔ x = y)
    (dv : 5 ∣ weighted a b c u v w + weighted d e f x y z) : False := by
  apply pair l r tot pa pb pc pd pe pf dv
  rcases patterns u v w x y z active cut miss step same with
    (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩) <;>
    simp [weighted]

end ConductorDescent.Interval.Small.Signs
