module

public import ConductorDescent.Interval.LiftRules
public import ConductorDescent.Interval.NineColumnsMod

/-!
# Weighting the projected lags

The right lag goes from the source to the target.
For a source minus target difference use the digits of
its inverse. The weight vanishes at the identity.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset Digits

variable {H : Type v} [CommGroup H] {σ : H →* Three} (C : Chart σ)

/-- The weight on a lag with the prescribed low difference. -/
@[expose]
def charge (sq : Bool) (r : Fin 3) (t : H) : F :=
  let w := C.cell.symm t⁻¹
  if w.1 = r then weight sq w.2 else 0

theorem charge_cell (sq : Bool) (r x y : Fin 3) (u v : F) :
    charge C sq r ((C.cell (x,u))⁻¹ * C.cell (y,v)) =
      if y = x-r then weight sq (u-v + debt C.carry x y) else 0 := by
  have eq : x-y = r ↔ y = x-r := by
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]
  simp only [charge,mul_inv_rev,inv_inv]
  rw [mul_comm,C.difference,C.cell.symm_apply_apply]
  simp only [eq]

variable [Fintype H]

/-- A weighted column product at a pair of labels. -/
@[expose]
def pair (sq : Bool) (r : Fin 3) (f g : H → ℕ) : F :=
  ∑ t, ((∑ y, f y * g (y*t) : ℕ) : F) * charge C sq r t

theorem pair_eq (sq : Bool) (r : Fin 3) (f g : H → ℕ) :
    pair C sq r f g = ∑ x, ∑ u, ∑ v,
      (f (C.cell (x,u)) : F) * (g (C.cell (x-r,v)) : F) *
        weight sq (u-v + debt C.carry x (x-r)) := by
  simp only [pair,Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [sum_comm,← Equiv.sum_comp C.cell,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft ((C.cell (x,u))⁻¹)),
    ← Equiv.sum_comp C.cell,Fintype.sum_prod_type,sum_comm]
  simp only [Equiv.coe_mulLeft,mul_inv_cancel_left,charge_cell,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte]

/-- Weighted sum of the column for a grade and a colour difference. -/
@[expose]
def columnSum (A : H → Fin 49 → ℕ) (sq : Bool) (r : Fin 3) (up : Bool) (c : Fin 7) :
    F := ∑ t, (mass A t (join (level up) c) : F) * charge C sq r t

theorem combined {A B : H → Fin 49 → ℕ} (h : Divisible A B) (sq : Bool) (r : Fin 3)
    (up : Bool) (c : Fin 7) :
    columnSum C A sq r up c + columnSum C B sq r up c = 0 := by
  rw [columnSum,columnSum,← sum_add_distrib]
  refine sum_eq_zero fun t _ => ?_
  rw [← add_mul,← Nat.cast_add]
  by_cases e : t = 1
  · have f : C.cell.symm 1 = (0,0) := C.base ▸ C.cell.symm_apply_apply (0,0)
    have z : charge C sq r 1 = 0 := by
      simp [charge,f,weight]
    rw [e,z,mul_zero]
  have m := h t e (level up) (by cases up <;> simp [level]) c
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr m,zero_mul]

end ConductorDescent.Interval.Lift
