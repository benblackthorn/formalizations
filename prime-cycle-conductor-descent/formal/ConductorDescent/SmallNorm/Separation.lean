module

public import ConductorDescent.SmallNorm.MomentCodes

/-!
# Separating two sites

A linear relation with coefficients 1 and −1 at two sites and
zero elsewhere would force their positions to coincide. A finite witness specifies a weight
and the ordered pair. Each weight is checked independently on the
three families of short cycles.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Finset

universe u

variable {G : Type u} [CommGroup G] {n d r : ℕ}
  {D : Fin d → ℕ} {W : Fin n → ℕ} {t : Fin n ≃ G}

/-- Read the low-end-first four-bit fields of a weight. -/
@[expose]
def digit (z i : ℕ) : ℕ := (z >>> (4 * i)) % 16

/-- The first index has coefficient one, the second minus one. -/
@[expose]
def Separates (D : Fin d → ℕ) (W : Fin n → ℕ) (z i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ i ≠ j ∧ ∀ a : Fin n, coefficient n D (digit z) (W a) =
    if a.val = i then 1 else if a.val = j then n - 1 else 0

/-- A packed witness stores the two sites and the weight index. -/
@[expose]
def witness (D : Fin d → ℕ) (W : Fin n → ℕ) (book : Fin (r + 1) → ℕ)
    (key : ℕ) : Prop :=
  Separates D W (book (Fin.ofNat _ (key / 256 % 16))) (key / 16 % 16) (key % 16)

theorem Equations.apart (sys : Equations D W t) {z i j : ℕ}
    (test : BaseTest n (digit z)) (hit : Separates D W z i j) : False := by
  obtain ⟨hi, hj, ne, coeff⟩ := hit
  let a : Fin n := ⟨i, hi⟩
  let b : Fin n := ⟨j, hj⟩
  let := Fintype.ofEquiv (Fin n) t
  have size : Fintype.card G = n := (Fintype.card_congr t).symm.trans (Fintype.card_fin n)
  have neg (x : G) : x ^ (n - 1) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← size, pow_card_eq_one]
  have point (x : Fin n) :
      t x ^ coefficient n D (digit z) (W x) =
        (if x = a then t x else 1) * (if x = b then (t x)⁻¹ else 1) := by
    have ea : x.val = i ↔ x = a := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have eb : x.val = j ↔ x = b := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [coeff, ea, eb]
    by_cases ha : x = a
    · have hb : x ≠ b := fun h => ne (congrArg Fin.val (ha.symm.trans h))
      simp [ha, show a ≠ b by rwa [← ha]]
    by_cases hb : x = b
    · simp only [ite_eq_right ha, ite_eq_left hb, one_mul, neg]
    simp [ha, hb]
  have eq := sys _ test
  simp only [point, prod_mul_distrib, Fintype.prod_ite_eq'] at eq
  exact ne (congrArg Fin.val (t.injective (mul_inv_eq_one.mp eq)))

theorem Equations.no_witness (sys : Equations D W t) {book : Fin (r + 1) → ℕ}
    (valid : ∀ i, BaseTest n (digit (book i))) {key : ℕ}
    (hit : witness D W book key) : False :=
  sys.apart (valid _) hit

end ConductorDescent.SmallNorm.Time
