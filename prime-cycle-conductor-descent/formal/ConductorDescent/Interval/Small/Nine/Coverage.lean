module

public import ConductorDescent.Interval.Small.Nine.Positive
import ConductorDescent.Interval.AssemblyBags

/-!
# Reading all signed rows at order nine
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ a b c x y : ℂ} {i j s l : ℕ}


private theorem at_mark (hk : 0 < k) (pa : p.Prime) (ha : a ∈ roots k)
    (hit : 1 ∈ cycleBag p a) : cycleBag p a = cycleBag p 1 :=
  Eight.cycle_by_power pa (letter_ne_zero hk.ne' ha) one_ne_zero (cycle_power pa hit).symm

theorem signed_lists (h : IsPrimitiveRoot ξ 105)
    (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 9)
    (legal : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) : Fits ξ (rowBag A) := by
  rcases inventory ho least size legal sign with u | u | u
  · obtain ⟨a, ha, b, hb, eq⟩ := u.plus (by omega)
    exact realizes_positive h (letter_ne_zero ho.pos.ne' ha) (letter_ne_zero ho.pos.ne' hb) eq
  · obtain ⟨_, _, _, a, ha, b, hb, eq⟩ := u.minus (by omega)
    rw [Assembly.completed] at eq
    have hit : 1 ∈ cycleBag 3 a + cycleBag 7 b := eq ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hit with left | right
    · rw [at_mark ho.pos u.left ha left] at eq
      exact realizes_negative h u.right (.inr (.inr ⟨rfl, rfl⟩)) (letter_ne_zero ho.pos.ne' hb) eq
    rw [at_mark ho.pos u.right hb right, add_comm] at eq
    exact realizes_negative h u.left (.inl ⟨rfl, rfl⟩) (letter_ne_zero ho.pos.ne' ha) eq
  obtain ⟨_, _, _, a, ha, b, hb, eq⟩ := u.minus (by omega)
  rw [Assembly.completed] at eq
  have hit : 1 ∈ cycleBag 5 a + cycleBag 5 b := eq ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_add.mp hit with left | right
  · rw [at_mark ho.pos u.left ha left] at eq
    exact realizes_negative h u.right (.inr (.inl ⟨rfl, rfl⟩)) (letter_ne_zero ho.pos.ne' hb) eq
  rw [at_mark ho.pos u.right hb right, add_comm] at eq
  exact realizes_negative h u.left (.inr (.inl ⟨rfl, rfl⟩)) (letter_ne_zero ho.pos.ne' ha) eq

end ConductorDescent.Interval.Small.NineSites
