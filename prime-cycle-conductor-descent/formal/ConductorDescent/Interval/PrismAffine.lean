module

public import ConductorDescent.Interval.DigitsCode

/-!
# Reindexing the binary colours

Scale the colours by a common unit, then shift only the
unmarked colours. On differences a borrow occurs when
the first endpoint has grade zero and the second grade one.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- The colour part of the change on letters and on differences. -/
@[expose]
def offset (d s i : Fin 7) : Fin 7 := if i = 6 then d-1-s else i*s

/-- Relabel a letter without changing its grade. -/
@[expose]
def relabel (d s : Fin 7) (j : Fin 49) : Fin 49 :=
  join (grade j) (d * (digits.symm j).2 + offset d s (grade j))

theorem relabel_join (d s i c : Fin 7) :
    relabel d s (join i c) = join i (d*c + offset d s i) := by
  change relabel d s (digits (i,c)) = _
  unfold relabel
  rw [Equiv.symm_apply_apply]
  change join (grade (join i c)) (d*c+offset d s (grade (join i c))) = _
  rw [grade_join]

theorem relabel_zero (d s : Fin 7) : relabel d s 0 = 0 := by
  rw [show (0 : Fin 49) = join 0 0 by rfl, relabel_join]
  simp [offset]

variable {d : Fin 7}

theorem relabel_inj (ne : d ≠ 0) (s : Fin 7) : Function.Injective (relabel d s) := by
  have cancel (c k : Fin 7) : d*c = d*k → c = k :=
    (by decide : ∀ u : Fin 7, u ≠ 0 → ∀ c k : Fin 7, u*c = u*k → c = k) d ne c k
  intro i j
  obtain ⟨⟨a,c⟩,rfl⟩ := digits.surjective i
  obtain ⟨⟨b,k⟩,rfl⟩ := digits.surjective j
  change relabel d s (join a c) = relabel d s (join b k) → _
  rw [relabel_join,relabel_join]
  intro h
  have e : (a,d*c+offset d s a) = (b,d*k+offset d s b) := digits.injective h
  obtain ⟨rfl,t⟩ := Prod.mk.inj e
  rw [cancel _ _ (add_right_cancel t)]

theorem relabel_sub (d s i j)
    (hi : grade i = 0 ∨ grade i = 1) (hj : grade j = 0 ∨ grade j = 1) :
    relabel d s (i-j) = relabel d s i - relabel d s j := by
  obtain ⟨⟨a,x⟩,rfl⟩ := digits.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := digits.surjective j
  change grade (join a x) = 0 ∨ grade (join a x) = 1 at hi
  change grade (join b y) = 0 ∨ grade (join b y) = 1 at hj
  rw [grade_join] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (by decide +kernel : ∀ d s x y, relabel d s (join 0 x - join 0 y) =
      relabel d s (join 0 x) - relabel d s (join 0 y)) d s x y
  · exact (by decide +kernel : ∀ d s x y, relabel d s (join 0 x - join 1 y) =
      relabel d s (join 0 x) - relabel d s (join 1 y)) d s x y
  · exact (by decide +kernel : ∀ d s x y, relabel d s (join 1 x - join 0 y) =
      relabel d s (join 1 x) - relabel d s (join 0 y)) d s x y
  exact (by decide +kernel : ∀ d s x y, relabel d s (join 1 x - join 1 y) =
    relabel d s (join 1 x) - relabel d s (join 1 y)) d s x y

end ConductorDescent.Interval.Prism
