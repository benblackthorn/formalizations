module

public import ConductorDescent.Applications.OddInventory
public import ConductorDescent.Applications.MotionParity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Changing coordinates on the odd masks

Read a mask at a nonzero dilation followed by translation.
The centroid records the translation. An autocorrelation
count simply reads the dilated lag.
-/

public section

namespace ConductorDescent.OddCatalog

/-- The preimage under the affine map. -/
@[expose]
def pull (a b : ZMod 29) (S : Finset (ZMod 29)) : Finset (ZMod 29) :=
  Finset.univ.filter fun x => a * x + b ∈ S

variable {a b : ZMod 29} {S T : Finset (ZMod 29)}

theorem pull_mem {x : ZMod 29} : x ∈ pull a b S ↔ a * x + b ∈ S := by
  simp [pull]

theorem pull_id (S : Finset (ZMod 29)) : pull 1 0 S = S := by
  ext x
  rw [pull_mem, one_mul, add_zero]

theorem pull_twice (a b c d : ZMod 29) (S : Finset (ZMod 29)) :
    pull a b (pull c d S) = pull (c * a) (c * b + d) S := by
  ext x
  rw [pull_mem, pull_mem, pull_mem, mul_add, mul_assoc, add_assoc]

private theorem image_pull (ha : a ≠ 0) (b : ZMod 29) (S : Finset (ZMod 29)) :
    (pull a b S).image (fun x => a * x + b) = S := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  ext y
  rw [Finset.mem_image]
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact pull_mem.mp hx
  have he : a * ((y - b) / a) + b = y := by
    rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  exact ⟨_, pull_mem.mpr (by rwa [he]), he⟩

private theorem injective (ha : a ≠ 0) (b : ZMod 29) :
    Function.Injective (fun x => a * x + b) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  intro x y he
  exact mul_left_cancel₀ ha (add_right_cancel he)

theorem pull_card (ha : a ≠ 0) (b : ZMod 29) (S : Finset (ZMod 29)) :
    (pull a b S).card = S.card := by
  exact (Finset.card_image_of_injective _ (injective ha b)).symm.trans
    (congrArg Finset.card (image_pull ha b S))

theorem pull_sum (ha : a ≠ 0) (b : ZMod 29) (S : Finset (ZMod 29)) :
    ∑ x ∈ S, x = a * (∑ x ∈ pull a b S, x) + S.card * b := by
  have he := Finset.sum_image (s := pull a b S) (f := fun x => x)
    (injective ha b).injOn
  rw [image_pull ha] at he
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, pull_card ha, nsmul_eq_mul]

theorem pull_lag (ha : a ≠ 0) (b : ZMod 29) (S : Finset (ZMod 29)) (t : ZMod 29) :
    differenceCount (pull a b S) (pull a b S) t = differenceCount S S (a * t) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  rw [Motion.overlap, Motion.overlap, ← e.sum_comp
    (fun x => if x ∈ S ∧ x + a * t ∈ S then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : e i = a * i + b := rfl
  simp only [pull_mem, he, mul_add, add_right_comm (a * i) (a * t) b]

theorem opposite_lag (S : Finset (ZMod 29)) (t : ZMod 29) :
    differenceCount S S (-t) = differenceCount S S t := by
  rw [Motion.overlap, Motion.overlap, ← Equiv.sum_comp (Equiv.addRight t)
    (fun i => if i ∈ S ∧ i + -t ∈ S then (1 : ℕ) else 0)]
  simp only [Equiv.coe_addRight, add_neg_cancel_right, and_comm]

theorem Allowed.nonzero (h : Allowed S) : (S.card : ZMod 29) ≠ 0 := by
  intro he
  exact h.2.1.not_ge (Nat.le_of_dvd h.1 ((ZMod.natCast_eq_zero_iff _ _).mp he))

theorem pull_origin (h : Allowed S) (ha : a ≠ 0)
    (hs : ∑ x ∈ S, x = 0) (ht : ∑ x ∈ T, x = 0) (he : pull a b S = T) :
    b = 0 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hx := pull_sum ha b S
  rw [hs, he, ht, mul_zero, zero_add] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left h.nonzero

end ConductorDescent.OddCatalog
