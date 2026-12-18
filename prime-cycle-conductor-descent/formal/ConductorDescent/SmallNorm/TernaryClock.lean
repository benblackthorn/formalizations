module

public import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.Realization
import Mathlib.Data.ZMod.Defs

/-!
# Affine coordinates at order eleven

Two distinct sites can always be taken as the origin and unit
of time. A change of origin leaves the products at a fixed lag
unchanged as a multiset. A change of unit permutes the lags
by multiplication in the prime field.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset ConductorDescent.Interval Fin.CommRing

universe u

variable {G : Type u} [Group G] {e f : Fin 11 ≃ G} {x y : G}

/-- Numbering the elements of the time group from a generator. -/
structure Clock (e : Fin 11 ≃ G) : Prop where
  zero : e 0 = 1
  add : ∀ i j, e (i + j) = e i * e j

theorem Clock.power (c : Clock e) (i : Fin 11) (j : ℕ) : e (i * (j : Fin 11)) = e i ^ j := by
  induction j with
  | zero => simp [c.zero]
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, c.add, ih, pow_succ]

theorem Clock.unit (c : Clock e) (d : Clock f) :
    ∃ j : Fin 11, j ≠ 0 ∧ ∀ i, f i = e (j * i) := by
  let j := e.symm (f 1)
  have eq : e j = f 1 := e.apply_symm_apply _
  refine ⟨j, ?_, ?_⟩
  · intro h
    have one : f 1 = f 0 := by rw [← eq, h, c.zero, d.zero]
    exact (by decide : (1 : Fin 11) ≠ 0) (f.injective one)
  intro i
  have first := c.power j i.val
  have second := d.power 1 i.val
  simpa only [Fin.cast_val_eq_self, one_mul, eq] using second.trans
    ((congrArg (· ^ i.val) eq.symm).trans first.symm)

/-- Read a row from the site x. -/
@[expose]
def fromSite (e : Fin 11 ≃ G) (x : G) (A : G → ℂ) (i : Fin 11) := A (x * e i)

variable [Fintype G]

theorem anchored (size : Fintype.card G = 11) (ne : x ≠ y) :
    ∃ e : Fin 11 ≃ G, Clock e ∧ x * e 1 = y := by
  let g := x⁻¹ * y
  have nz : g ≠ 1 := fun h => ne (inv_mul_eq_one.mp h)
  have prime : (Fintype.card G).Prime := by rw [size]; decide
  have ord := ((Nat.dvd_prime prime).mp (orderOf_dvd_card (x := g))).resolve_left
    (fun h => nz (orderOf_eq_one_iff.mp h))
  rw [size] at ord
  have bij : Function.Bijective (fun i : Fin 11 => g ^ i.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [size]⟩
    intro i j same
    exact Fin.ext (pow_injOn_Iio_orderOf (x := g) (show i.val < orderOf g by omega)
      (show j.val < orderOf g by omega) same)
  refine ⟨Equiv.ofBijective _ bij, ⟨by simp, ?_⟩, by simp [g]⟩
  intro i j
  simp only [Equiv.ofBijective_apply, Fin.val_add]
  have reduce (a : ℕ) : g ^ (a % 11) = g ^ a := by rw [← ord, pow_mod_orderOf]
  rw [reduce, pow_add]

theorem Clock.count (c : Clock e) (x : G) (A : G → ℂ) (t : Fin 11) (z : ℂ) :
    (products (e t) A).count z =
      ∑ i, if fromSite e x A i * star (fromSite e x A (i + t)) = z then 1 else 0 := by
  rw [products, count_rowBag, occurrences, card_filter,
    ← Equiv.sum_comp (e.trans (Equiv.mulLeft x))]
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, fromSite, c.add, mul_assoc]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
