module

public import ConductorDescent.SmallNorm.TernaryCandidate
public import ConductorDescent.SmallNorm.TernaryWeights

/-!
# Products in one coset of the fifteenth roots

The two exponents of a product are obtained by subtraction. A
product outside the principal coset contributes zero in all six
comparisons. The first comparison is unchanged by renaming the
five classes inside each coset.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {H : ℕ → ℂ} {z w : ℂ} {m k x y : ℕ}

/-- Difference in the fifth-root labels. -/
@[expose]
def gap5 (x y : ℕ) := ((tone x).val + 5 - (tone y).val) % 5

/-- Difference in the cubic phases. -/
@[expose]
def gap3 (x y : ℕ) := (x % 3 + 3 - y % 3) % 3

/-- Use the residue from 0 to 6, its negative modulo seven or zero by cubic exponent. -/
@[expose]
def signed (a b : ℕ) := if b = 0 then a else if b = 1 then (7 - a) % 7 else 0

/-- Signed weight of a pair in one coset, zero for a pair from different cosets. -/
@[expose]
def weight (m x y : ℕ) :=
  if x / 15 = y / 15 then signed (alpha m (gap5 x y)) (gap3 x y) else 0

theorem weight_small (m x y : ℕ) : weight m x y ≤ 6 := by
  have := alpha_small m (gap5 x y)
  unfold weight signed
  split_ifs <;> omega

theorem main_tuned (n k x y : ℕ) :
    weight 0 (tuned n k x) (tuned n k y) = weight 0 x y := by
  simp only [weight, tuned_class, gap3, tuned_cube]
  by_cases h : x / 15 = y / 15
  · have gap (i j : ℕ) : gap5 i j = 0 ↔ tone i = tone j := by
      rw [gap5, Fin.ext_iff]
      omega
    simp only [alpha, ↓reduceIte, gap, tuned_tone, h, (face_inj _).eq_iff]
  simp only [ite_eq_right h]

private theorem factors_unique (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    {i j : Fin 5} {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    z ^ i.val * w ^ a = z ^ j.val * w ^ b ↔ i = j ∧ a = b := by
  refine ⟨fun eq => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have p (u v : ℕ) : (z ^ u * w ^ v) ^ 6 = z ^ u := by
    rw [mul_pow, letter_of_dvd (by decide : 3 ∣ 6) (letter_pow hw.pow_eq_one), mul_one,
      pow_right_comm z, show 6 = 5 + 1 from rfl, pow_succ, hz.pow_eq_one, one_mul]
  have h := congrArg (fun x : ℂ => x ^ (6 : ℕ)) eq
  rw [p, p] at h
  have v := mul_left_cancel₀ (pow_ne_zero j.val (hz.ne_zero (by decide)))
    (h ▸ eq : z ^ j.val * w ^ a = z ^ j.val * w ^ b)
  exact ⟨Fin.ext (hz.pow_inj i.isLt j.isLt h), hw.pow_inj ha hb v⟩

private theorem signed_cast (a b : ℕ) (ha : a < 7) :
    (signed a b : ZMod 7) =
      a * ((if b = 0 then 1 else 0) - if b = 1 then 1 else 0) := by
  have h : ∀ j : Fin 7, (((7 - j.val) % 7 : ℕ) : ZMod 7) = -(j.val : ZMod 7) := by decide
  unfold signed
  split_ifs <;> simp [h ⟨a, ha⟩]
  omega

theorem term_inside (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (a : Fin 5) {b : ℕ} (hb : b < 3) (m : ℕ) :
    term z w (z ^ a.val * w ^ b) m = signed (alpha m a.val) b := by
  have u (d : Fin 5) : z ^ a.val * w ^ b = z ^ d.val ↔ a = d ∧ b = 0 := by
    simpa using factors_unique (i := a) (j := d) hz hw hb (by decide : 0 < 3)
  have v (d : Fin 5) : z ^ a.val * w ^ b = z ^ d.val * w ↔ a = d ∧ b = 1 := by
    simpa using factors_unique (i := a) (j := d) hz hw hb (by decide : 1 < 3)
  rw [term, sum_eq_single a]
  · simp only [u, v, true_and, signed_cast _ _ (alpha_small _ _)]
  · intro d _ ne
    simp [u, v, ne.symm]
  simp

theorem term_outside (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    {x : ℂ} (h : x ^ 15 ≠ 1) (m : ℕ) : term z w x m = 0 := by
  apply sum_eq_zero
  intro d _
  have unit : (z ^ d.val) ^ 15 = 1 := letter_of_dvd (by decide : 5 ∣ 15)
    (letter_pow hz.pow_eq_one)
  have first : x ≠ z ^ d.val := fun eq => h (eq.symm ▸ unit)
  have next : x ≠ z ^ d.val * w := fun eq => h (by
    rw [eq, mul_pow, unit, letter_of_dvd (by decide : 3 ∣ 15) hw.pow_eq_one, one_mul])
  simp [first, next]

private theorem product_inside (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (eq : x / 15 = y / 15) (u : symbol z w H y * star (symbol z w H y) = 1) :
    symbol z w H x * star (symbol z w H y) = z ^ gap5 x y * w ^ gap3 x y := by
  have a : z ^ gap5 x y * z ^ (tone y).val = z ^ (tone x).val := by
    rw [← pow_add, ← mod_power hz, show (gap5 x y + (tone y).val) % 5 = (tone x).val by
      unfold gap5; omega]
  have b : w ^ gap3 x y * w ^ (y % 3) = w ^ (x % 3) := by
    rw [← pow_add, ← mod_power hw, show (gap3 x y + y % 3) % 3 = x % 3 by unfold gap3; omega]
  have e : symbol z w H x = (z ^ gap5 x y * w ^ gap3 x y) * symbol z w H y := by
    change H (x / 15) * z ^ (tone x).val * w ^ (x % 3) =
      _ * (H (y / 15) * z ^ (tone y).val * w ^ (y % 3))
    rw [eq, ← a, ← b]
    ac_rfl
  rw [e, mul_assoc, u, mul_one]

theorem product_weight (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (u : symbol z w H y * star (symbol z w H y) = 1)
    (same : H (x / 15) ^ 15 = H (y / 15) ^ 15 → x / 15 = y / 15) (m : ℕ) :
    term z w (symbol z w H x * star (symbol z w H y)) m = weight m x y := by
  unfold weight
  split
  · rename_i eq
    rw [product_inside hz hw eq u]
    exact term_inside hz hw ⟨gap5 x y, Nat.mod_lt _ (by decide)⟩
      (Nat.mod_lt _ (by decide)) _
  rename_i ne
  rw [term_outside hz hw, Nat.cast_zero]
  intro h
  apply ne
  apply same
  rw [← symbol_power hz hw H x, ← symbol_power hz hw H y]
  rw [← one_mul (symbol z w H y ^ 15), ← h, mul_pow, mul_assoc,
    ← mul_pow, mul_comm (star _), u, one_pow, mul_one]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
