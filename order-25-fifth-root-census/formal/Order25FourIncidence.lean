module

public import Mathlib.Data.Fintype.BigOperators

/-! Derive the fixed-point average for a finite quotient under a right action. -/

public section

namespace LegendrePairs.Order25.FourByFour

variable {A X Q : Type} [Fintype A] [Fintype X] [Fintype Q] [DecidableEq X]

/-- Count the points unchanged by the specified action element. -/
@[expose]
def fixed (act : A → X → X) (a : A) : ℕ :=
  ∑ x, if act a x = x then 1 else 0

/-- Finite quotient, written for a right action by pullback.
    A group law supplies left multiplication as the permutation e.
    No freeness or stabilizer cardinality is assumed. -/
theorem fibre_average (act : A → X → X) (q : X → Q)
    (onto : Function.Surjective q)
    (same : ∀ x y, q x = q y ↔ ∃ a, act a x = y)
    (right : ∀ a, ∃ e : Equiv.Perm A, ∀ b x, act (e b) x = act b (act a x)) :
    (∑ a, fixed act a) = Fintype.card A * Fintype.card Q := by
  classical
  let r : Q → X := fun t => Classical.choose (onto t)
  have hr (t : Q) : q (r t) = t := Classical.choose_spec (onto t)
  have atBase (x : X) :
      (∑ a, if act a x = x then 1 else 0 : ℕ) =
      ∑ a, if act a (r (q x)) = x then 1 else 0 := by
    obtain ⟨a,ha⟩ := (same (r (q x)) x).mp (hr (q x))
    obtain ⟨e,he⟩ := right a
    have lift (b : A) : act (e b) (r (q x)) = act b x := by rw [he,ha]
    simpa only [lift] using
      (Equiv.sum_comp e (fun b => if act b (r (q x)) = x then (1 : ℕ) else 0))
  have unique (a : A) (x : X) :
      (∑ t : Q, if act a (r t) = x then 1 else 0 : ℕ) =
      if act a (r (q x)) = x then 1 else 0 := by
    refine Finset.sum_eq_single (q x) ?_ ?_
    · intro t _ ht
      exact ite_eq_right fun e => ht ((hr t).symm.trans
        ((same (r t) x).mpr ⟨a,e⟩))
    · simp
  calc
    _ = ∑ x, ∑ a, if act a x = x then 1 else 0 := by
      unfold fixed
      rw [Finset.sum_comm]
    _ = ∑ x, ∑ a, ∑ t : Q, if act a (r t) = x then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [atBase]
      exact Finset.sum_congr rfl fun a _ => (unique a x).symm
    _ = ∑ a, ∑ t : Q, ∑ x, if act a (r t) = x then 1 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp

end LegendrePairs.Order25.FourByFour
