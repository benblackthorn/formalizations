module

public import ConductorDescent.SmallNorm.WaveGroup
public import ConductorDescent.SmallNorm.FifthProjection
import ConductorDescent.Interval.Realization

/-!
# Numbering the sites

Sites zero through four are the rotations. The other five are
their products with the chosen involution. The involution fixes
or reverses rotation, giving the two multiplication tables.
The two starting sites may be chosen independently.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Finset Boundary Wave ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {s : G → Bool} {g t : G}

/-- Right translation in the cyclic or dihedral group. -/
@[expose]
def move (d : Bool) (i j : Fin 10) : Fin 10 :=
  ⟨(i.val + if d ∧ 5 ≤ i.val then 4 * j.val else j.val) % 5 +
    5 * ((i.val / 5 + j.val / 5) % 2), by omega⟩

private def point (g t : G) (i : Fin 10) : G := g ^ i.val * t ^ (i.val / 5)

private theorem changes (r : Coordinates s g t) :
    ∃ d : Bool, ∀ i j : Fin 10,
      t ^ (i.val / 5) * g ^ j.val =
        g ^ (if d ∧ 5 ≤ i.val then 4 * j.val else j.val) * t ^ (i.val / 5) := by
  rcases r.directions with comm | inv
  · exact ⟨false, fun i j => by simpa using
      ((comm.comm.pow_left (i.val / 5)).pow_right j.val).eq⟩
  refine ⟨true, fun i j => ?_⟩
  by_cases hi : 5 ≤ i.val
  · rw [show i.val / 5 = 1 by omega, pow_one, ite_eq_left ⟨rfl, hi⟩, pow_mul]
    have out : s (t * g ^ j.val) ≠ true := by rw [r.sides.orbit r.inside]; exact r.outside
    have h := inv _ out
    rw [mul_inv_rev, inv _ r.outside] at h
    rw [show g ^ 4 = g⁻¹ by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, show 4 + 1 = 5 from rfl, ← r.five, pow_orderOf_eq_one]]
    rw [inv_pow, h]
  simp [hi, show i.val / 5 = 0 by omega]

private theorem onto (r : Coordinates s g t) : Function.Bijective (point g t) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [r.size]⟩
  have read (i : Fin 10) : s (point g t i) = true ↔ i.val / 5 = 0 := by
    unfold point
    by_cases h : i.val / 5 = 0
    · simp [h, r.inner]
    simp [show i.val / 5 = 1 by omega, r.outer]
  intro i j eq
  have same : i.val / 5 = j.val / 5 := by
    have : i.val / 5 = 0 ↔ j.val / 5 = 0 := by rw [← read, ← read, eq]
    omega
  unfold point at eq
  rw [same] at eq
  have mod : i.val % 5 = j.val % 5 := by
    rw [← r.five]
    exact pow_injOn_Iio_orderOf (x := g)
      (Nat.mod_lt _ (by rw [r.five]; decide)) (Nat.mod_lt _ (by rw [r.five]; decide)) (by
        dsimp
        rw [pow_mod_orderOf, pow_mod_orderOf]
        exact mul_right_cancel eq)
  exact Fin.ext (by omega)

/-- A labelling by the ten indices, based at the identity. -/
structure Clock (d : Bool) (e : Fin 10 ≃ G) : Prop where
  one : e 0 = 1
  mul : ∀ i j, e (move d i j) = e i * e j

theorem clock (size : Fintype.card G = 10) : ∃ d, ∃ e : Fin 10 ≃ G, Clock d e := by
  obtain ⟨s, sides⟩ := partition size
  obtain ⟨g, t, r⟩ := coordinates size sides
  obtain ⟨d, eq⟩ := changes r
  refine ⟨d, Equiv.ofBijective _ (onto r), by simp [point], ?_⟩
  intro i j
  have power (n : ℕ) : g ^ (n % 5) = g ^ n := by rw [← r.five, pow_mod_orderOf]
  have turn (n : ℕ) : t ^ (n % 2) = t ^ n := by rw [← r.two, pow_mod_orderOf]
  have low : (move d i j).val % 5 =
      (i.val + if d ∧ 5 ≤ i.val then 4 * j.val else j.val) % 5 := by
    unfold move
    dsimp
    omega
  have high : (move d i j).val / 5 = (i.val / 5 + j.val / 5) % 2 := by
    unfold move
    dsimp
    omega
  simp only [Equiv.ofBijective_apply, point]
  rw [← power (move d i j).val, low, high, power, turn, pow_add, pow_add, mul_assoc,
    mul_assoc, ← mul_assoc (t ^ _), eq]
  simp only [mul_assoc]

variable {d : Bool} {e : Fin 10 ≃ G}

/-- A code for the word, allowing a separate starting site on each row. -/
@[expose]
def based (e : Fin 10 ≃ G) (x : G) (U : G → ℂ) (i : Fin 10) := U (x * e i)

theorem based_bag (e : Fin 10 ≃ G) (x : G) (U : G → ℂ) :
    rowBag (based e x U) = rowBag U := by
  apply Multiset.ext.mpr
  intro z
  rw [count_rowBag, count_rowBag, occurrences, occurrences, card_filter, card_filter]
  exact Equiv.sum_comp (e.trans (Equiv.mulLeft x)) (fun y => if U y = z then 1 else 0)

theorem Clock.count (h : Clock d e) (x : G) (U : G → ℂ) (t : Fin 10) (z : ℂ) :
    (products (e t) U).count z =
      ∑ i, if based e x U i * star (based e x U (move d i t)) = z then 1 else 0 := by
  rw [products, count_rowBag, occurrences, card_filter,
    ← Equiv.sum_comp (e.trans (Equiv.mulLeft x))]
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, based, h.mul, mul_assoc]

end ConductorDescent.SmallNorm.Time.Ten.Fibre
