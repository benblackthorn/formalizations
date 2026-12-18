module

public import ConductorDescent.Interval.DigitsColumns
public import ConductorDescent.Interval.TimePowers
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Exponent counts for projected rows

A power map into the pth roots labels each row by residues. The right
lag gives the difference of the labels, with two extra zeros for the
corrected list.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset Digits
open scoped Classical

universe u

variable {m p : ℕ} [NeZero p] {G : Type u} {A B : G → ℂ} {a b : G → Fin p}

/-- The root represented by a residue. -/
@[expose]
noncomputable def value (i : Fin p) : ℂ := root p ^ i.val

theorem value_zero : value (0 : Fin p) = 1 := pow_zero _

theorem value_inj : Function.Injective (value (p := p)) := fun i j h =>
  Fin.ext ((root_primitive p (NeZero.ne p)).pow_inj i.isLt j.isLt h)

theorem value_one (i : Fin p) : 1 = value i ↔ i = 0 := by
  rw [← value_zero (p := p),value_inj.eq_iff,eq_comm]

theorem value_mem (i : Fin p) : value i ∈ roots p :=
  letter_pow (root_primitive p (NeZero.ne p)).pow_eq_one

theorem index {z : ℂ} (hz : z ^ p = 1) : ∃ i : Fin p, z = value i := by
  obtain ⟨j,lt,eq⟩ := (root_primitive p (NeZero.ne p)).eq_pow_of_pow_eq_one hz
  exact ⟨⟨j,lt⟩,eq.symm⟩

theorem value_sub (i j : Fin p) : value (i - j) = value i * star (value j) := by
  have h := root_primitive p (NeZero.ne p)
  rw [star_eq_inv (NeZero.ne p) (value_mem j), ← div_eq_mul_inv,
    eq_div_iff (letter_ne_zero (NeZero.ne p) (value_mem j))]
  unfold value
  rw [← pow_add, ← pow_mod_orderOf, ← h.eq_orderOf, ← Fin.val_add, sub_add_cancel]

/-- Exponents after raising to a common power. -/
@[expose]
def Reads (m : ℕ) (A : G → ℂ) (a : G → Fin p) : Prop :=
  ∀ x, A x ^ m = value (a x)

theorem read (h : ∀ x, (A x ^ m) ^ p = 1) : ∃ a : G → Fin p, Reads m A a := by
  choose a e using fun x => index (h x)
  exact ⟨a,e⟩

variable [Fintype G]

theorem Reads.count (ha : Reads m A a) (i : Fin p) :
    powerCount m (value i) (rowBag A) = (sites a i).card := by
  simp only [powerCount_row,ha _,value_inj.eq_iff,sites,card_filter]

theorem Reads.row (ha : Reads m A a) {z : ℂ} (mem : z ∈ rowBag A) : (z ^ m) ^ p = 1 := by
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp mem
  rw [ha]
  exact value_mem _

variable [Group G]

theorem Reads.products (ha : Reads m A a) (t : G) (i : Fin p) :
    powerCount m (value i) (Boundary.products t A) = column a t i := by
  simp only [Boundary.products,powerCount_row,mul_pow,← star_pow,ha _,← value_sub,
    value_inj.eq_iff,column]

theorem Reads.corrected (ha : Reads m A a) (hb : Reads m B b) (t : G) (i : Fin p) :
    powerCount m (value i) (rowBag (correctedList A B t)) =
      (if i = 0 then 2 else 0) + column a t i + column b t i := by
  simp only [Time.corrected_power,ha.products,hb.products,value_one]

theorem Reads.labels (ha : Reads m A a) (hb : Reads m B b) (t : G)
    {z : ℂ} (mem : z ∈ rowBag (correctedList A B t)) : (z ^ m) ^ p = 1 := by
  obtain ⟨(_ | x) | (_ | x),_,rfl⟩ := Multiset.mem_map.mp mem
  · simp [correctedList,completedRow]
  · change ((A x * star (A (x*t))) ^ m) ^ p = 1
    rw [mul_pow,← star_pow,ha,ha,← value_sub]
    exact value_mem _
  · simp [correctedList,completedRow]
  change ((B x * star (B (x*t))) ^ m) ^ p = 1
  rw [mul_pow,← star_pow,hb,hb,← value_sub]
  exact value_mem _

end ConductorDescent.Interval.SignedEven
