module

public import ConductorDescent.Applications.PentagonProbe
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Product form of a field sample

The two linear evaluations at opposite characters multiply
to the transform of the edge counts. Their products on linked
rows therefore add to fifty.
-/

public section

namespace ConductorDescent.Pentagon

variable {p q m : ℕ} [NeZero q] [NeZero m]

namespace Probe

/-- Character of a cell in the array. -/
@[expose]
def weight (u : Probe p q m) (j : ZMod m) (d : Digit q) : ZMod p :=
  u.time j * u.letter d

/-- Evaluate at the character or its inverse. -/
@[expose]
def line (u : Probe p q m) (rev : Bool) (F : Frame q m) : ZMod p :=
  ∑ j, ∑ d, (F j d : ZMod p) * (if rev then u.weight (-j) (-d) else u.weight j d)

/-- Product of the two evaluations. -/
@[expose]
def sample (u : Probe p q m) (F : Frame q m) := u.line false F * u.line true F

private theorem product_edge (u : Probe p q m) (F : Frame q m) :
    u.sample F = ∑ j, ∑ d, u.weight j d * edge F j d := by
  let f (a : ZMod m × Digit q) := (F a.1 a.2 : ZMod p) * u.weight a.1 a.2
  let g (a : ZMod m × Digit q) := (F a.1 a.2 : ZMod p) * u.weight (-a.1) (-a.2)
  have he : u.sample F = (∑ a, f a) * ∑ a, g a := by
    simp [sample, line, Fintype.sum_prod_type, f, g]
  rw [he, Finset.sum_mul]
  have hh (a : ZMod m × Digit q) :
      f a * ∑ b, g b = ∑ b, f a * g (a-b) := by
    rw [← Equiv.sum_comp (Equiv.subLeft a), Finset.mul_sum]
    rfl
  simp_rw [hh]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type, edge, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have ht : u.time i * u.time (-(i-j)) = u.time j := by
    rw [← u.time_add, ← sub_eq_add_neg, sub_sub_cancel]
  have hl : u.letter x * u.letter (-(x-d)) = u.letter d := by
    rw [← u.letter_add, ← sub_eq_add_neg, sub_sub_cancel]
  dsimp only [f, g, weight, Prod.fst_sub, Prod.snd_sub]
  rw [Nat.cast_mul, ← ht, ← hl]
  ring

theorem sample_eq (u : Probe p q m) (F : Frame q m) :
    transformed u F = u.sample F - 25 := by
  rw [product_edge]
  simp only [transformed, charge, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
    Int.cast_ofNat, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · simp only [weight, mul_assoc]
  simp [mark, u.letter_zero, u.time_zero]

end Probe

theorem Linked.sample [Fact p.Prime] {F G : Frame q m} (h : Linked F G) (u : Probe p q m) :
    u.sample F + u.sample G = 50 := by
  have he := h.cancel u
  rw [Probe.sample_eq, Probe.sample_eq, sub_add_sub_comm, sub_eq_zero] at he
  rw [he]
  norm_num

end ConductorDescent.Pentagon
