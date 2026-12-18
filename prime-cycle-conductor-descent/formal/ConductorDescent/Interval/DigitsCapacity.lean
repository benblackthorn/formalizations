module

public import ConductorDescent.Interval.DigitsView
import ConductorDescent.Interval.NineSixColumns

/-!
# Minimum mass of each occupied rectangle

A rectangle dominates its own support in the corresponding
column even if the second row uses reversed lags.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three}
  {a b : G → Fin 49} {p : Shape} {ε : Bool} {d : Fin 7}

private theorem applies (n : Fintype.card G = 27) (onto : Function.Surjective π)
    {a : G → Fin 7} {w : G → ℕ} (low : ∀ t, column a t d ≤ w t) (dv : ∀ t, 7 ∣ w t)
    (j : Fin 7) (h : Fin 3) :
    7 * Nine.minSix (Nine.read π (sites a j) (sites a (j - d)) h) ≤
      ∑ t with π t = Multiplicative.ofAdd h, w t := by
  refine Nine.minimumSix n onto (fun t => le_trans ?_ (low t)) dv h
  rw [column_cuts]
  exact single_le_sum (f := fun k => cuts (sites a k) (sites a (k - d)) t)
    (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem Oriented.divides (h : Oriented a b p ε) (ne : d ≠ 0)
    (t : G) : 7 ∣ column (grade ∘ a) t d + column (grade ∘ b) (turn ε t) d := by
  simpa only [signed_grade, signed_column] using h.original.divides ne t

theorem Oriented.occupancy (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) (ne : d ≠ 0) (j : Fin 7) (y : Fin 3) :
    let c := grade ∘ a
    let f := grade ∘ b
    let ρ := view π ε
    let u := Multiplicative.ofAdd y
    let M := mass (table π c) u d + mass (table ρ f) u d
    7 * Nine.minSix (Nine.read π (sites c j) (sites c (j - d)) y) ≤ M ∧
    7 * Nine.minSix (Nine.read ρ (sites f j) (sites f (j - d)) y) ≤ M := by
  intro c f ρ u M
  let w (t : G) := column c t d + column f (turn ε t) d
  have fact (g : G →* Nine.Three) (v : G → Fin 7) :
      (∑ t with g t = u, column v t d) = mass (table g v) u d := by
    refine Eq.trans ?_ (fibre_mass g v u d)
    congr 2
  have total : (∑ t with π t = u, w t) = M := by
    unfold w M
    rw [sum_add_distrib, fact, ← fact ρ]
    apply congrArg (_ + ·)
    exact sum_equiv (turn ε) (fun x => by simp [ρ, view_turn]) (fun x _ => rfl)
  have dv (t : G) : 7 ∣ w t := h.divides ne t
  rw [← total]
  refine ⟨applies (a := c) n onto (fun t => Nat.le_add_right _ _) dv j y, ?_⟩
  have sum : (∑ t with π t = u, w t) = ∑ t with ρ t = u, w ((turn ε).symm t) :=
    sum_equiv (turn ε) (fun x => by simp [ρ, view_turn]) (fun x _ => by simp)
  rw [sum]
  refine applies (a := f) n (view_onto onto ε) ?_ (fun t => dv ((turn ε).symm t)) j y
  intro t
  simp [w]

end ConductorDescent.Interval.Digits
