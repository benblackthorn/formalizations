module

public import ConductorDescent.SmallNorm.PentadOrbits
import ConductorDescent.Interval.Alphabet
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import Mathlib.Data.ZMod.Units

/-!
# Energy of the two pentads in a row

Restrict the lag equations to the subgroup of order five. The two
rows together have energy twelve at the trivial character and
twenty-two at the other characters. At each character this total
bounds either row separately. Unit powers preserve the equations.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {g : G} {X Y : Fin 5 → G}
  {k : ℕ} {A B : G → ℂ} {z : ℂ}

/-- The two right orbits, in a common cyclic order. -/
structure Pentads (g : G) (X Y : Fin 5 → G) : Prop where
  ord : orderOf g = 5
  cover : ∀ f : G → ℂ, ∑ t, f t = ∑ i, f (X i) + ∑ i, f (Y i)
  first : ∀ i j, X (i + j) = X i * g ^ j.val
  second : ∀ i j, Y (i + j) = Y i * g ^ j.val

theorem number_pentads {s : G → Bool} {r : Fin 126} {t : Fin 10 ≃ G}
    (sides : Sides s) (aligned : Aligned s r t) :
    ∃ (g : G) (p q : Fin 24), p.val < 6 ∧ Function.Bijective (order p) ∧
      Function.Bijective (order q) ∧ Pentads g (fun i => t (slot r true (order p i)))
        (fun i => t (slot r false (order q i))) := by
  obtain ⟨g, inside, ne, step⟩ := aligned.start sides
  obtain ⟨p, low, bp, hp⟩ := aligned.orders sides inside ne true
  obtain ⟨q, _, bq, hq⟩ := aligned.orders sides inside ne false
  have ord := sides.order inside ne
  refine ⟨g, p, q, low step, bp, bq, ord, ?_, ?_, ?_⟩
  · intro f
    rw [sum_sites t r]
    exact congrArg₂ (· + ·) (Equiv.sum_comp (Equiv.ofBijective _ bp) _).symm
      (Equiv.sum_comp (Equiv.ofBijective _ bq) _).symm
  · intro i j
    rw [hp, hp, orbit_add ord, mul_assoc]
  intro i j
  rw [hq, hq, orbit_add ord, mul_assoc]

theorem lift_unit (hk : 0 < k) {d m : ℕ} (hd : 0 < d) (cop : m.Coprime d) :
    ∃ a : ℕ, a.Coprime k ∧ a ≡ m [MOD d] := by
  let : NeZero (k * d) := ⟨(Nat.mul_pos hk hd).ne'⟩
  obtain ⟨u, eq⟩ := ZMod.unitsMap_surjective (dvd_mul_left d k) (ZMod.unitOfCoprime m cop)
  refine ⟨(u : ZMod (k * d)).val, (ZMod.val_coe_unit_coprime u).of_dvd_right
    (dvd_mul_right _ _), (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [← ZMod.cast_eq_val, ← ZMod.unitsMap_val (dvd_mul_left d k), eq, ZMod.coe_unitOfCoprime]

theorem power_pair (hk : 0 < k) (pair : (A, B) ∈ legendrePairs k G) {m : ℕ}
    (unit : m.Coprime k) : ((fun i => A i ^ m), (fun i => B i ^ m)) ∈ legendrePairs k G := by
  refine ⟨fun i => letter_pow (pair.1 i), fun i => letter_pow (pair.2.1 i), fun t ne => ?_⟩
  have zero : rowSum (correctedList A B t) = ((0 : ℤ) : ℂ) := by
    rw [Int.cast_zero]
    exact Interval.corrected_zero pair ne
  have van := Interval.sum_pow hk unit (Interval.corrected_row pair.1 pair.2.1 t) zero
  have same (i) : correctedList A B t i ^ m =
      correctedList (fun x => A x ^ m) (fun x => B x ^ m) t i := by
    rcases i with (_ | i) | (_ | i) <;> simp [correctedList, completedRow, mul_pow]
  simp only [same, Interval.corrected_sum, Int.cast_zero] at van
  change autocorrelation (fun x => A x ^ m) t + autocorrelation (fun x => B x ^ m) t = -2
  linear_combination van

/-- The squared modulus at a fifth-root character. -/
@[expose]
noncomputable def amplitude (z : ℂ) (W : Fin 5 → ℂ) : ℝ :=
  ‖∑ i, W i * z ^ i.val‖ ^ 2

private theorem expand (hz : z ^ 5 = 1) (W : Fin 5 → ℂ) :
    (amplitude z W : ℂ) =
      ∑ j : Fin 5, (∑ i, W i * star (W (i + j))) * star (z ^ j.val) := by
  rw [amplitude, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, star_sum,
    sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm (f := fun (j i : Fin 5) => W i * star (W (i + j)) * star (z ^ j.val))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine sum_congr rfl fun j _ => ?_
  have add : z ^ (i + j).val = z ^ i.val * z ^ j.val := by
    rw [Fin.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz, pow_add]
  have letter : IsLetter 5 (z ^ i.val) := letter_pow hz
  have one : z ^ i.val * star (z ^ i.val) = 1 := by
    rw [star_eq_inv (by decide) letter, mul_inv_cancel₀ (letter_ne_zero (by decide) letter)]
  change (W i * z ^ i.val) * star (W (i + j) * z ^ (i + j).val) = _
  rw [add, star_mul', star_mul']
  linear_combination W i * star (W (i + j)) * star (z ^ j.val) * one

theorem Pentads.energy (layout : Pentads g X Y) (hz : z ^ 5 = 1) (W : G → ℂ) :
    (amplitude z (W ∘ X) : ℂ) + amplitude z (W ∘ Y) =
      ∑ j : Fin 5, autocorrelation W (g ^ j.val) * star (z ^ j.val) := by
  rw [expand hz, expand hz, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [autocorrelation, layout.cover, add_mul]
  simp only [Function.comp_apply, layout.first, layout.second]

private theorem total (hk : 0 < k) (size : Fintype.card G = 10) (ord : orderOf g = 5)
    (pair : (A, B) ∈ legendrePairs k G) (hz : z ^ 5 = 1) :
    (∑ j : Fin 5, (autocorrelation A (g ^ j.val) + autocorrelation B (g ^ j.val)) *
      star (z ^ j.val)) = if z = 1 then 12 else 22 := by
  have diag (W : G → ℂ) (row : IsRow k W) : autocorrelation W 1 = 10 := by
    have unit (x : G) : W x * star (W x) = 1 := by
      rw [star_eq_inv hk.ne' (row _), mul_inv_cancel₀ (letter_ne_zero hk.ne' (row _))]
    simp only [autocorrelation, mul_one, unit, sum_const, card_univ, size]
    norm_num
  have lag (j : Fin 5) : autocorrelation A (g ^ j.val) + autocorrelation B (g ^ j.val) =
      (if j = 0 then 22 else 0) - 2 := by
    by_cases zero : j = 0
    · norm_num [zero, diag A pair.1, diag B pair.2.1]
    have ne : g ^ j.val ≠ 1 := fun eq =>
      zero (Fin.ext (Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one eq) (ord.symm ▸ j.isLt)))
    simp [zero, pair.2.2 _ ne]
  simp only [lag, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true, Fin.val_zero, pow_zero, star_one, mul_one, ← mul_sum, ← star_sum]
  split
  · next h => norm_num [h]
  next h =>
    have none : (∑ i : Fin 5, z ^ i.val) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n)]
      exact (mul_eq_zero.mp ((geom_sum_mul z 5).trans (by rw [hz, sub_self]))).resolve_right
        (sub_ne_zero.mpr h)
    rw [none, star_zero, mul_zero, sub_zero]

theorem Pentads.bound (layout : Pentads g X Y) (hk : 0 < k) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (hz : z ^ 5 = 1) :
    amplitude z (A ∘ X) + amplitude z (A ∘ Y) ≤ if z = 1 then 12 else 22 := by
  have eq := (total hk size layout.ord pair hz)
  simp only [add_mul, sum_add_distrib, ← layout.energy hz] at eq
  have nonneg (W : Fin 5 → ℂ) : 0 ≤ amplitude z W := sq_nonneg _
  split <;> next h =>
    first | rw [ite_eq_left h] at eq | rw [ite_eq_right h] at eq
    apply_fun Complex.re at eq
    simp only [Complex.add_re, Complex.ofReal_re] at eq
    norm_num at eq
    linarith only [eq, nonneg (B ∘ X), nonneg (B ∘ Y)]

end ConductorDescent.SmallNorm.Time.Ten
