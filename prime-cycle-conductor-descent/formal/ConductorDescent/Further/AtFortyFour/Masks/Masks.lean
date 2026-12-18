module

public import ConductorDescent.Further.AtFortyFour.Masks.Trace
public import ConductorDescent.Further.AtFortyFour.Masks.Signs
import Mathlib.Tactic.FinCases

/-!
# The common choice for the two masks

The two choices at a frequency are shared because the cross-correlations,
as well as the autocorrelations, vanish at every lag.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- Two masks, each given by one ternary word per fibre. -/
abbrev Masks := Bool → I → Word

/-- Every shifted overlap sum for either pair of masks, including a mask with itself, vanishes
modulo three. -/
@[expose]
def Vanishing (k : Bool) (m : Masks) : Prop :=
  ∀ a b d j, ∑ c, ∑ i, m a c i * m b (plus k c d) (i+j) = 0

theorem at_lag (w : J → E) (add : ∀ u v, w (u+v) = w u * w v)
    (x y : Word) :
    (∑ j, embed (∑ i, x i * y (i+j)) * w j) =
      transform (fun i => w (-i)) x * transform w y := by
  simp only [map_sum, sum_mul, map_mul]
  rw [sum_comm, transform, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [transform, mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft i)]
  apply sum_congr rfl
  intro j _
  change embed (x i) * embed (y (i+j)) * w j =
    embed (x i) * w (-i) * (embed (y (i+j)) * w (i+j))
  rw [mul_mul_mul_comm (embed (x i)) (w (-i)), ← add, neg_add_cancel_left]

theorem transform_row (w : J → E) (x : I → Word) (i : I) :
    transform w (row x i) = row (fun c => transform w (x c)) i := by
  fin_cases i <;> simp only [Fin.isValue, row, transform_add, transform_sub]

theorem row_apply (x : I → Word) (i : I) (j : J) :
    row x i j = row (fun c => x c j) i := by
  fin_cases i <;> rfl

theorem row_inverse (x : I → ZMod 3) (c : I) : row (row x) c = x c := by
  revert x c
  decide +kernel

namespace Vanishing

variable {k : Bool} {m : Masks}

theorem product (h : Vanishing k m) (w : J → E)
    (add : ∀ u v, w (u+v) = w u * w v) (a b : Bool) (i : I) :
    transform (fun j => w (-j)) (row (m a) i) * transform w (row (m b) i) = 0 := by
  rw [transform_row, transform_row]
  apply sign_product k _ i
  intro d
  simp_rw [← at_lag w add]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← sum_mul, ← map_sum, h, map_zero, zero_mul]

private theorem constant (x : Word) :
    transform (fun _ => 1) x = embed (∑ i, x i) := by
  simp only [transform, mul_one, map_sum]

theorem weight (h : Vanishing k m) (a : Bool) (c : I) : ∑ j, m a c j = 0 := by
  have all (i : I) : row (fun t => ∑ j, m a t j) i = 0 := by
    have e := h.product (fun _ => 1) (fun _ _ => (one_mul 1).symm) a a i
    rw [constant, ← sq, sq_eq_zero_iff, map_eq_zero_iff _ embed.injective] at e
    fin_cases i <;> simpa only [Fin.isValue, row, Pi.add_apply, Pi.sub_apply,
      sum_add_distrib, sum_sub_distrib] using e
  rw [← row_inverse (fun t => ∑ j, m a t j) c, funext all]
  fin_cases c <;> simp [row]

theorem oriented (h : Vanishing k m) (w : Frequency) (i : I) :
    (∀ a, transform w.wave (row (m a) i) = 0) ∨
    (∀ a, transform w.reflect.wave (row (m a) i) = 0) := by
  apply or_iff_not_imp_left.mpr
  intro bad
  push Not at bad
  obtain ⟨b, hb⟩ := bad
  exact fun a => (mul_eq_zero.mp (h.product w.wave w.add a b i)).resolve_right hb

end Vanishing

end ConductorDescent.FortyFour
