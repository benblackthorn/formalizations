module

public import ConductorDescent.Interval.DigitsOriented

/-!
# Changing the two origins independently

Left translations commute with every right lag. This allows
the two rows to begin their quotient tables at independently
chosen time fibres.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}
  {m : Fin 7 → ℕ} {p : Shape} {ε : Bool}

/-- Read the row with the new left origin. -/
@[expose]
def rebase (a : G → Fin 49) (u : G) : G → Fin 49 := fun x => a (u * x)

private theorem restore (a : G → Fin 49) (u : G) (j : Fin 49) :
    count (adjoin (rebase a u)) j = count (adjoin a) j := by
  rw [count, count, Fintype.sum_option, Fintype.sum_option]
  exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.mulLeft u)
    (fun x => if a x = j then 1 else 0))

theorem Uniform.rebase (l : Uniform (adjoin a) m) (u : G) : Uniform (adjoin (rebase a u)) m :=
  fun j => (restore a u j).trans (l j)

private theorem restoreLags (a b : G → Fin 49) (u v t : G) (j : Fin 49) :
    count (pooled (rebase a u) (rebase b v) t) j = count (pooled a b t) j := by
  have diff_eq (e : G → Fin 49) (w : G) : diff (rebase e w) t = rebase (diff e t) w := by
    ext x
    simp [diff, rebase, mul_assoc]
  have expand (a b : G → Fin 49) :
      count (pooled a b t) j = count (adjoin (diff a t)) j + count (adjoin (diff b t)) j := by
    rw [count, Fintype.sum_sum_type]
    rfl
  rw [expand, expand, diff_eq, diff_eq, restore, restore]

theorem Admissible.rebase (h : Admissible a b) (u v : G) :
    Admissible (rebase a u) (rebase b v) := by
  obtain ⟨m, l⟩ := h.1
  obtain ⟨r, s⟩ := h.2.1
  refine ⟨⟨m, l.rebase u⟩, ⟨r, s.rebase v⟩, fun t ne => ?_⟩
  obtain ⟨k, w⟩ := h.2.2 t ne
  exact ⟨k, fun j => (restoreLags a b u v t j).trans (w j)⟩

theorem Oriented.rebase (h : Oriented a b p ε) (u v : G) :
    Oriented (rebase a u) (rebase b v) p ε :=
  ⟨h.left.rebase u, h.right.rebase v, h.original.rebase u v⟩

end ConductorDescent.Interval.Digits
