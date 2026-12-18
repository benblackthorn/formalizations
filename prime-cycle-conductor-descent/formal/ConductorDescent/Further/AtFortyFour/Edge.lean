module

public import ConductorDescent.Further.AtFortyFour.Fibres.Cells
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Pascal moments of the first-digit packets

Expanding the exponent difference as a sum separates the start
from the end of an edge. Each term now lives on two fibres.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n r : ℕ}

/-- The degree-`r` binomial coefficient of the exponent difference `x + (q-y)` on edges of
first-digit difference `s`, and zero elsewhere. -/
def edge (q r : ℕ) (s : ZMod 3) (x y : ℕ) : ZMod 3 :=
  if (x : ZMod 3) - y = s then pascal r (x + (q-y)) else 0

private theorem edge_split (q r : ℕ) (s : ZMod 3) (x y : ℕ) :
    edge q r s x y =
    ∑ b : ZMod 3, ∑ uv ∈ antidiagonal r,
      (if (x : ZMod 3) = b then pascal uv.1 x else 0) *
      (if (y : ZMod 3) = b-s then pascal uv.2 (q-y) else 0) := by
  rw [sum_eq_single_of_mem (x : ZMod 3) (mem_univ _)]
  · have iff : (y : ZMod 3) = x-s ↔ (x : ZMod 3) - y = s := by
      rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
    simp only [edge, ite_true, iff, mul_ite, mul_zero, sum_ite_irrel,
      sum_const_zero, pascal, Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul]
  intro b _ h
  simp [Ne.symm h]

theorem packet_moments (H : Higher 3 n G) (s : ZMod 3) (hs : s ≠ 0)
    (t : G) (hr : r < 2 * 3^(n+1)) :
    ∑ x, edge (3^(n+2)) r s (H.high x).val (H.high (x*t)).val = 0 := by
  let z := univ.filter fun x => digit H x - digit H (x*t) = s
  let diff (x : G) := (H.high x).val + (3^(n+2) - (H.high (x*t)).val)
  have hz : ∑ x : z, H.root ^ diff x = 0 := by
    rw [sum_coe_sort z (fun x => H.root ^ diff x), sum_filter]
    refine Eq.trans ?_ (packet H (dvd_pow_self 3 (Nat.succ_ne_zero n))
      s ((active_iff s).mpr hs) t)
    apply sum_congr rfl
    intro x _
    dsimp only [diff]
    rw [← Nat.add_sub_assoc (H.high (x*t)).isLt.le, power_difference H.primitive]
    rfl
  have h := all_moments H.primitive hr (fun x : z => diff x) hz
  rw [sum_coe_sort z (fun x => pascal r (diff x)), sum_filter] at h
  exact h

variable (H : Higher 3 n G) (f : Chart k G) (w : Frequency)

private theorem on_two (c t : I) (s : ZMod 3) (r : ℕ) :
    (∑ j, embed (∑ i, edge (3^(n+2)) r s (code H f c i) (code H f t (i+j))) *
      w.reflect.wave j) =
    ∑ b, ∑ uv ∈ antidiagonal r,
      cell w H f b uv.1 c * opposite w H f (b-s) uv.2 t := by
  have turn (x y : Word) :
      transform w.wave x * transform w.reflect.wave y =
        ∑ j, embed (∑ i, x i * y (i+j)) * w.reflect.wave j := by
    rw [at_lag _ w.reflect.add]
    simp only [Frequency.reflect, neg_neg]
  have exchange {α : Type} (a : Finset α) (g : α → J → J → ZMod 3) :
      (∑ b ∈ a, ∑ j, embed (∑ i, g b i j) * w.reflect.wave j) =
      ∑ j, embed (∑ i, ∑ b ∈ a, g b i j) * w.reflect.wave j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, ← map_sum, sum_comm]
  simp only [cell, opposite, turn, exchange, cellWord, ← edge_split]

theorem cell_equations (s : ZMod 3) (hs : s ≠ 0) (d : I) (hr : r < 2 * 3^(n+1)) :
    ∑ c, ∑ b, ∑ uv ∈ antidiagonal r,
      cell w H f b uv.1 c * opposite w H f (b-s) uv.2 (plus k c d) = 0 := by
  simp_rw [← on_two]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h := packet_moments H s hs (f.lag (d,j)) hr
  rw [← Equiv.sum_comp f.point, Fintype.sum_prod_type] at h
  simp_rw [f.move] at h
  rw [← sum_mul, ← map_sum]
  exact mul_eq_zero_of_left (congrArg embed h |>.trans (map_zero _)) _

end ConductorDescent.FortyFour
