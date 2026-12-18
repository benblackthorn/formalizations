module

public import ConductorDescent.Applications.ArcSpin

/-!
# Reflecting a row independently

Reverse the time and the digit at once. This exchanges the
ends of each counted edge and hence preserves its charge.
At parity resolution it simply negates the digits.
-/

public section

namespace ConductorDescent.Pentagon.Parity

variable {m : ℕ}

/-- The reflection of both arguments of one row. -/
@[expose]
def mirror (F : Frame 5 m) : Frame 5 m := fun j d => F (-j) (-d)

theorem mirror_twice (F : Frame 5 m) : mirror (mirror F) = F := by
  funext j d
  simp [mirror]

theorem mirror_spin (a : ℕ) (F : Frame 5 m) : mirror (spin a F) = spin a (mirror F) := by
  funext j d
  simp [mirror, spin]

theorem size_mirror {F : Frame 5 m} (h : Sized F) : Sized (mirror F) :=
  fun j => (Equiv.sum_comp (Equiv.neg _) (F (-j))).trans (h (-j))

theorem parity_mirror (F : Row) : mirror F = spin 10 F := by
  funext j d
  rw [mirror, spin, show (2 : Digit 5)^10 = -1 by decide, neg_one_mul,
    show -j = j from (by decide : ∀ a : ZMod 2, -a = a) j]

theorem mirror_parent (hm : m = 2 ∨ m = 4) (F : Frame 5 (2*m)) :
    parent (mirror F) = mirror (parent F) := by
  have he : ∀ j : ZMod m,
      (-(j.val : ZMod (2*m)) = (-j).val ∧ -(↑j.val + m : ZMod (2*m)) = (-j).val + m) ∨
      (-(j.val : ZMod (2*m)) = (-j).val + m ∧ -(↑j.val + m : ZMod (2*m)) = (-j).val) := by
    rcases hm with rfl | rfl <;> decide +kernel
  funext j d
  simp only [parent, mirror]
  rcases he j with ⟨h,g⟩ | ⟨h,g⟩
  · rw [h,g]
  rw [h,g,add_comm]

variable [NeZero m]

theorem charge_mirror (F : Frame 5 m) (t : ZMod m) (d : Digit 5) :
    charge (mirror F) t d = charge F t d := by
  rw [charge, charge, edge, edge]
  apply congrArg (fun n : ℕ => (n : ℤ) - _)
  rw [← Equiv.sum_comp (Equiv.subLeft t) (fun j => ∑ x, F j x * F (j-t) (x-d))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft d)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mirror, Equiv.subLeft_apply, neg_sub, sub_right_comm t j t,
    sub_right_comm d x d, sub_self, zero_sub, neg_neg]
  exact Nat.mul_comm _ _

end ConductorDescent.Pentagon.Parity
