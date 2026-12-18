module

public import ConductorDescent.Applications.SoloRow

/-!
# The linear and quadratic tests on one row

Negating all signs in one parity class reverses the linear sum
and preserves the quadratic sum. Once those signs are fixed,
each skew constraint is linear in the other signs.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement

/-- Positions of the prescribed signs. -/
@[expose]
def chosen (b : Bool) (x : ℤ) : Bool := low x == b

/-- Sign, possibly reversed on the selected parity. -/
@[expose]
def label (b e : Bool) (x : ℤ) : ZMod 5 :=
  if high x = (chosen b x && e) then 1 else -1

/-- Signed indicator of the selected positions. -/
@[expose]
def kept (b e : Bool) (x : ℤ) : ZMod 5 :=
  if chosen b x then label b e x else 0

/-- One edge ending at a selected position. -/
def edge (b e : Bool) (x y : ℤ) : ZMod 5 :=
  if chosen b x then 0 else kept b e y * label b e x

/-- On a same-parity edge discard the product of equal signs. -/
@[expose]
def compareEdge (a b : Bool) (x y : ZMod 5) : ZMod 5 :=
  if a = b then x * y - 1 else 0

private theorem scalar : ∀ (i j : Fin 4) (b e : Bool),
    let x : ℤ := i.val
    let y : ℤ := j.val
    edge b e x y - edge b e y x =
      (if b = e then -1 else 1) * Refinement.turn ((x - y) % 4) ∧
    compareEdge (chosen b x) (chosen b y) (label b e x) (label b e y) =
      -2 * opposite ((x - y) % 4) := by
  decide +kernel

variable {U : Heights}

private theorem values (hu : FourCodes U) (b e : Bool) (i j : CyclicTime 29) :
    edge b e (U i) (U j) - edge b e (U j) (U i) =
      (if b = e then -1 else 1) * Refinement.turn ((U i - U j) % 4) ∧
    compareEdge (chosen b (U i)) (chosen b (U j)) (label b e (U i)) (label b e (U j)) =
      -2 * opposite ((U i - U j) % 4) := by
  let f (k : CyclicTime 29) : Fin 4 := ⟨(U k).toNat, by have := hu k; omega⟩
  have he (k) : ((f k).val : ℤ) = U k := Int.toNat_of_nonneg (hu k).1
  have hh := scalar (f i) (f j) b e
  simp only [he] at hh
  exact hh

theorem Separate.linear (h : Separate U) (hu : FourCodes U) (b e : Bool) (t : CyclicTime 29) :
    ∑ i, (if chosen b (U i) then 0 else
      (kept b e (U (i * t)) - kept b e (U (t⁻¹ * i))) * label b e (U i)) = 0 := by
  have he := Equiv.sum_comp (Equiv.mulRight t) (fun i => edge b e (U i) (U (t⁻¹ * i)))
  simp only [Equiv.coe_mulRight, mul_left_comm t⁻¹, inv_mul_cancel, mul_one] at he
  have hh (i) :
      (if chosen b (U i) then 0 else
        (kept b e (U (i * t)) - kept b e (U (t⁻¹ * i))) * label b e (U i)) =
      edge b e (U i) (U (i * t)) - edge b e (U i) (U (t⁻¹ * i)) := by
    simp only [edge, sub_mul]
    split <;> simp
  simp only [hh, Finset.sum_sub_distrib]
  rw [← he, ← Finset.sum_sub_distrib]
  simp only [fun i => (values hu b e i (i * t)).1, ← Finset.mul_sum]
  have hz := h.odd t
  simp only [difference] at hz
  rw [hz, mul_zero]

theorem Separate.quadratic (h : Separate U) (hu : FourCodes U) (b e : Bool)
    (t : CyclicTime 29) :
    ∑ i, compareEdge (chosen b (U i)) (chosen b (U (i * t)))
      (label b e (U i)) (label b e (U (i * t))) = 0 := by
  simp only [fun i => (values hu b e i (i * t)).2, ← Finset.mul_sum]
  have hz := h.even t
  simp only [difference] at hz
  rw [hz, mul_zero]

end ConductorDescent.Solo
