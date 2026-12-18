module

public import ConductorDescent.Further.AtFortyFour.Masks.ReadMasks
public import ConductorDescent.Further.AtFortyFour.Fibres.Pascal
import ConductorDescent.Further.AtFortyFour.Fibres.Rigidity

/-!
# Moments within one cell

If every transformed coefficient vanished, the six letters of
each moving cell would all be equal.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}

/-- The unreduced exponent of the higher row in fibre coordinates. -/
@[expose]
def code (H : Higher 3 n G) (f : Chart k G) (c : I) (j : J) : ℕ :=
  (H.high (f.point (c,j))).val

theorem code_lt (H : Higher 3 n G) (f : Chart k G) (c : I) (j : J) :
    code H f c j < 3^(n+2) := (H.high _).isLt

/-- The degree-`r` Pascal coefficients on sites with first digit `b`, extended by zero. -/
@[expose]
def cellWord (v : J → ℕ) (b : ZMod 3) (r : ℕ) : Word :=
  fun i => if (v i : ZMod 3) = b then pascal r (v i) else 0

/-- The transform of the selected cell’s degree-`r` coefficients at frequency `w`. -/
@[expose]
noncomputable def cell (w : Frequency) (H : Higher 3 n G) (f : Chart k G)
    (b : ZMod 3) (r : ℕ) (c : I) : E :=
  transform w.wave (cellWord (code H f c) b r)

/-- The transform at the reciprocal frequency, using coefficients of the complementary
exponents. -/
@[expose]
noncomputable def opposite (w : Frequency) (H : Higher 3 n G) (f : Chart k G)
    (b : ZMod 3) (r : ℕ) (c : I) : E :=
  transform w.reflect.wave (fun i => if (code H f c i : ZMod 3) = b then
    pascal r (3^(n+2) - code H f c i) else 0)

variable {H : Higher 3 n G} {f : Chart k G} {w : Frequency}

theorem hit_iff (a : Bool) (c : I) (i : J) :
    f.masks H a c i = 1 ↔ (code H f c i : ZMod 3) = colour a := by
  unfold Chart.masks digit code
  split <;> simp_all

theorem in_six {a : Bool} {c : I} {j : J} (h : f.masks H a c = translate j) (i : J) :
    (code H f c i : ZMod 3) = colour a ↔ i-j ∈ six := by
  rw [← hit_iff, h]
  simp [translate]

theorem cell_empty {a : Bool} {c : I} (empty : f.masks H a c = 0) (i : J) :
    (code H f c i : ZMod 3) ≠ colour a := by
  rw [ne_eq, ← hit_iff, empty, Pi.zero_apply]
  exact zero_ne_one

theorem zero_cell {a : Bool} {c : I} (empty : f.masks H a c = 0) (r : ℕ) :
    cell w H f (colour a) r c = 0 := by
  simp [cell, transform, cellWord, cell_empty empty]

theorem on_six {a : Bool} {c : I} {j : J} (h : f.masks H a c = translate j)
    (hw : w.Kills) (z : ∀ r ≤ 3^(n+1), cell w H f (colour a) r c = 0)
    (i : J) (mem : i-j ∈ six) : code H f c i = code H f c j := by
  apply letters_equal (code_lt ..) (code_lt ..)
  intro r hr
  have sup (t : J) (nt : t-j ∉ six) : cellWord (code H f c) (colour a) r t = 0 := by
    rw [cellWord, ite_eq_right (mt (in_six h t).mp nt)]
  have eq := constant_on_six w hw _ (z r hr) j sup i mem
  rw [cellWord, cellWord, ite_eq_left ((in_six h i).mpr mem),
    ite_eq_left ((in_six h j).mpr (by rw [sub_self]; decide))] at eq
  exact eq

theorem opposite_value {a : Bool} {c : I} {j : J}
    (h : f.masks H a c = translate j) (hw : w.Kills) :
    opposite w H f (colour a) 0 c = w.wave (-j) := by
  rw [opposite, transform, ← Equiv.sum_comp (Equiv.addLeft j)]
  simp only [Equiv.coe_addLeft, in_six h, add_sub_cancel_left, pascal,
    Nat.choose_zero_right, Nat.cast_one, apply_ite embed, map_one, map_zero,
    ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  change ∑ i ∈ six, w.wave (-(j+i)) = _
  simp_rw [neg_add, w.add, ← mul_sum, opposite_six w hw, mul_one]

end ConductorDescent.FortyFour
