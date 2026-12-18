module

public import ConductorDescent.Interval.TriangleCodes
public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Interval.Realization

/-!
# Testing the three cyclic lags

When a list consists of triangles, every three letters with the
same cube have equal multiplicities. The weights of such a triple
sum to twice the chosen modulus. This applies separately over every
target cube, and a translation of either row preserves the test.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

/-- Multiplicities agree at equal cubes. -/
@[expose]
def Balanced (X : Multiset ℂ) : Prop :=
  ∀ x y : ℂ, x ^ 3 = y ^ 3 → X.count x = X.count y

/-- Weight the three values in one specified class. -/
@[expose]
noncomputable def measure (inside : Bool) (z : ℂ) (t : Fin 3) (x : ℂ) : ℕ :=
  ∑ a : Fin 3, if x = z * root 3 ^ a.val then weight inside t a else 0

theorem measure_at (inside : Bool) {z : ℂ} (nz : z ≠ 0) (t a : Fin 3) :
    measure inside z t (z * root 3 ^ a.val) = weight inside t a := by
  have iff (b : Fin 3) : z * root 3 ^ a.val = z * root 3 ^ b.val ↔ a = b := by
    rw [mul_right_inj' nz]
    exact ⟨fun h => Fin.ext ((root_primitive 3 (by decide)).pow_inj a.isLt b.isLt h),
      fun h => by rw [h]⟩
  simp [measure, iff]

theorem measure_away (inside : Bool) {z x : ℂ} (ne : x ^ 3 ≠ z ^ 3) (t : Fin 3) :
    measure inside z t x = 0 := by
  have miss (a : Fin 3) : x ≠ z * root 3 ^ a.val := by
    rintro rfl
    rw [mul_pow, pow_right_comm, (root_primitive 3 (by decide)).pow_eq_one, one_pow, mul_one] at ne
    exact ne rfl
  simp [measure, miss]

private theorem divisible {I : Type} [Fintype I] {W : I → ℂ} (h : Balanced (rowBag W))
    (inside : Bool) (z : ℂ) (t : Fin 3) : modulus inside ∣ ∑ i, measure inside z t (W i) := by
  have eq (a : Fin 3) : (∑ i, if W i = z * root 3 ^ a.val then weight inside t a else 0) =
      (rowBag W).count z * weight inside t a := by
    have power : (z * root 3 ^ a.val) ^ 3 = z ^ 3 := by
      rw [mul_pow, pow_right_comm, (root_primitive 3 (by decide)).pow_eq_one, one_pow, mul_one]
    rw [← h _ _ power, count_rowBag, occurrences, Finset.card_filter, Finset.sum_mul]
    simp [ite_mul]
  unfold measure
  rw [Finset.sum_comm]
  simp only [eq, Fin.sum_univ_three, ← Nat.left_distrib, weight_sum]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

/-- Score all three corrected lags on a single row. -/
@[expose]
noncomputable def score (inside : Bool) (z : ℂ) (W : Fin 8 → ℂ) : ℕ :=
  ∑ t, (measure inside z t 1 +
    ∑ x, measure inside z t (W x / W (x + lag t)))

/-- Read a row after an arbitrary translation. -/
@[expose]
def atOrigin (A : CyclicTime 8 → ℂ) (u : CyclicTime 8) : Fin 8 → ℂ :=
  fun x => A (Multiplicative.ofAdd (α := ZMod 8) x * u)

private theorem transformed {k : ℕ} (hk : k ≠ 0) {A : CyclicTime 8 → ℂ}
    (ha : IsRow k A) (u : CyclicTime 8) (f : ℂ → ℕ) (r : Fin 8) :
    (∑ x, f (A x * star (A (x * Multiplicative.ofAdd (α := ZMod 8) r)))) =
      ∑ i, f (atOrigin A u i / atOrigin A u (i + r)) := by
  let e : Fin 8 ≃ CyclicTime 8 := Multiplicative.ofAdd.trans (Equiv.mulRight u)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_eq_inv hk (ha _), ← div_eq_mul_inv]
  change f (A (Multiplicative.ofAdd (α := ZMod 8) i * u) /
    A (Multiplicative.ofAdd (α := ZMod 8) i * u * Multiplicative.ofAdd (α := ZMod 8) r)) = _
  rw [mul_right_comm]
  rfl

/-- Each balanced corrected list gives a zero residue, with arbitrary
origin choices and arbitrary target. -/
theorem pooled {k : ℕ} (hk : k ≠ 0) {A B : CyclicTime 8 → ℂ} (ha : IsRow k A)
    (hb : IsRow k B)
    (h : ∀ t, t ≠ 1 → Balanced (rowBag (correctedList A B t)))
    (u v : CyclicTime 8) (inside : Bool) (z : ℂ) :
    modulus inside ∣ score inside z (atOrigin A u) + score inside z (atOrigin B v) := by
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun t _ => ?_
  have ne : (Multiplicative.ofAdd (lag t) : CyclicTime 8) ≠ 1 :=
    (show lag t ≠ 0 by revert t; decide)
  have eq := divisible (h _ ne) inside z t
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at eq
  rw [← transformed hk ha, ← transformed hk hb]
  exact eq

end ConductorDescent.Interval.Triangles
