module

public import ConductorDescent.Interval.Small.Nine.Layout

/-!
# The three increments after changing the lift
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

namespace Layout

variable {e : Fin 3 × Fin 3 ≃ Fin 9} (l : Layout e)

theorem index (i j : Fin 3) :
    atSite (l.v 0 ++ l.v 1 ++ l.v 2) (3*i.val+j.val) = atSite (l.v i) j.val := by
  unfold atSite
  have bound : (l.v 0 ++ l.v 1).length = 6 := by simp [l.len]
  have h0 := l.len 0
  have h1 := l.len 1
  fin_cases i
  · change ((l.v 0 ++ l.v 1 ++ l.v 2)[3*0+j.val]?).getD 0 = _
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      mul_zero, zero_add]
    rfl
  · change ((l.v 0 ++ l.v 1 ++ l.v 2)[3*1+j.val]?).getD 0 = _
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      h0, Nat.add_sub_cancel_left]
    rfl
  change ((l.v 0 ++ l.v 1 ++ l.v 2)[3*2+j.val]?).getD 0 = _
  rw [List.getElem?_append_right (by omega), bound, Nat.add_sub_cancel_left]
  rfl

theorem lookup (i : Fin 3) (j : ℕ) :
    atSite (l.v 0 ++ l.v 1 ++ l.v 2) (loc l.b i.val j) =
      (e (i,l.r i + Fin.ofNat 3 j)).val := by
  rw [orient_val, l.index, l.pos]

/-- Change of high coordinate aligning the first listed sites of fibres zero and one. -/
@[expose]
def shift : Fin 3 := l.r 1 - l.r 0

/-- Increment from fibre one to fibre two after the first increment has been set to zero. -/
@[expose]
def jump : Fin 3 := l.r 1 + l.shift - l.r 2

theorem step (m i : Fin 3) :
    l.r i + l.shift + carry m i =
      l.r (i+1) + Fin.ofNat 3 (coordinate m.val l.jump.val i.val) := by
  let v (a b c i : Fin 3) := if i=0 then a else if i=1 then b else c
  have law : ∀ a b c m i : Fin 3, v a b c i + (b-a) + carry m i =
      v a b c (i+1) + Fin.ofNat 3 (coordinate m.val (b+(b-a)-c).val i.val) := by
    decide +kernel
  have read (j : Fin 3) : v (l.r 0) (l.r 1) (l.r 2) j = l.r j := by fin_cases j <;> rfl
  simpa only [read, jump, shift] using law (l.r 0) (l.r 1) (l.r 2) m i

/-- Combine the layout with list n and carry m for the quotient and lift tests. -/
@[expose]
def draw (m : Fin 3) (hm : m.val < 2) (n : ℕ) (hn : n < 887) : Drawing m.val :=
  ⟨n, l.v 0, l.v 1, l.v 2, l.b, l.jump.val, hn, l.tri, l.bound _, l.bound _,
    l.bound _, panel_mem l.size hm l.jump.isLt⟩

end Layout

end ConductorDescent.Interval.Small.NineSites
