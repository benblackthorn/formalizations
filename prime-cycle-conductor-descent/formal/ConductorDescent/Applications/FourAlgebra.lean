module

public import ConductorDescent.Applications.TripleSkew
public import ConductorDescent.Applications.OrbitArrays

/-!
# Circulants on the additive time axis

Take products of coefficient vectors modulo the time period.
The two orientations of an edge are obtained by reversing
one of the factors.
-/

public section

namespace ConductorDescent.FourBlocks

open Triples

open Progression (Coeffs)

/-- A constant sequence. -/
@[expose]
def uniform (c : ZMod 5) : Coeffs := fun _ => c

/-- The circulant action on a vector. -/
@[expose]
def product (f g : Coeffs) : Coeffs := fun t => ∑ i, f i * g (t - i)

/-- Time reversal. -/
@[expose]
def back (f : Coeffs) : Coeffs := fun t => f (-t)

theorem product_comm (x y : Coeffs) : product x y = product y x := by
  funext t
  rw [product, product, ← Equiv.sum_comp (Equiv.subLeft t) (fun i => y i * x (t - i))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem product_assoc (x y z : Coeffs) :
    product (product x y) z = product x (product y z) := by
  funext t
  simp only [product, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => x i * y (j - i) * z (t - j))]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, sub_add_eq_sub_sub, mul_assoc]

theorem product_sub (x y z : Coeffs) : product x (y - z) = product x y - product x z := by
  funext t
  simp only [product, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem product_add (x y z : Coeffs) : product x (y + z) = product x y + product x z := by
  funext t
  simp only [product, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem product_uniform (x : Coeffs) (c : ZMod 5) :
    product x (uniform c) = uniform ((∑ i, x i) * c) := by
  funext t
  simp only [product, uniform, Finset.sum_mul]

theorem product_edge (S T : Part) : product (back (ink S)) (ink T) = edge S T := by
  funext t
  rw [product, ← Equiv.sum_comp (Equiv.neg _) (fun i => back (ink S) i * ink T (t - i))]
  simp only [Equiv.neg_apply, back, neg_neg, sub_neg_eq_add, add_comm t, edge]

theorem back_sum (x : Coeffs) : ∑ i, back x i = ∑ i, x i :=
  Equiv.sum_comp (Equiv.neg _) x

theorem product_scalar {x : Coeffs} {c k : ZMod 5}
    (h : ∀ t, x t = c + if t = 0 then k else 0) (y : Coeffs) (t : ZMod 29) :
    product x y t = (∑ i, y i) * c + k * y t := by
  rw [product_comm, product]
  simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sub_eq_zero]
  simp [mul_ite, mul_comm k]

end ConductorDescent.FourBlocks
