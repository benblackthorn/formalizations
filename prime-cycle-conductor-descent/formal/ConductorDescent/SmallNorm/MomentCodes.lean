module

public import ConductorDescent.SmallNorm.CompanionWeights
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.Realization

/-!
# Reading the weighted moment in coordinates

The companion sum is known up to sign. For the time moment this
sign is irrelevant. Each letter of the companion multiplies its
time by the difference of the two translated weights. Letters
outside the base coset do not contribute.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary Finset

universe u

variable {G : Type u} [CommGroup G] {n d k : ℕ} {ξ z : ℂ} {x : ℕ}
  {D : Fin d → ℕ} {W : Fin n → ℕ} {w : ℕ → ℕ}

/-- A code outside the range stands for a letter outside the base. -/
@[expose]
def Reads (ξ : ℂ) (x : ℕ) (z : ℂ) : Prop :=
  if x < 105 then z = ξ ^ x else z ^ 105 ≠ 1

/-- The list of marks, all in the base. -/
@[expose]
noncomputable def marks (ξ : ℂ) (D : Fin d → ℕ) : Multiset ℂ :=
  rowBag (fun i => ξ ^ D i)

/-- The exponent of one site in the weighted moment. -/
@[expose]
def coefficient (n : ℕ) (D : Fin d → ℕ) (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < 105 then
    ((∑ i, w ((x + 105 - D i) % 105)) + n - (∑ i, w ((D i + 105 - x) % 105)) % n) % n
  else 0

/-- The linear restrictions on the sites from all base weights. -/
@[expose]
def Equations (D : Fin d → ℕ) (W : Fin n → ℕ) (t : Fin n ≃ G) : Prop :=
  ∀ w : ℕ → ℕ, BaseTest n w → ∏ i, t i ^ coefficient n D w (W i) = 1

private theorem scalar (g : G) (pos : 0 < n) (exp : g ^ n = 1) (a b : ℕ) :
    g ^ ((a + n - b % n) % n) = g ^ a / g ^ b := by
  apply mul_right_cancel (b := g ^ b)
  rw [div_mul_cancel, ← pow_eq_pow_mod _ exp, pow_eq_pow_mod b exp, ← pow_add,
    Nat.sub_add_cancel (by have := Nat.mod_lt b pos; omega), pow_add, exp, mul_one]

theorem residue_power (h : IsPrimitiveRoot ξ 105) (i : ℕ) {j : ℕ} (hj : j < 105) :
    ξ ^ ((i + 105 - j) % 105) = ξ ^ i / ξ ^ j := by
  rw [mod_power h, eq_div_iff (pow_ne_zero _ (h.ne_zero (by decide))), ← pow_add,
    Nat.sub_add_cancel (by omega), pow_add, h.pow_eq_one, mul_one]

private theorem power_weight (h : IsPrimitiveRoot ξ 105) (w : ℕ → ℕ) (g : G)
    (i : ℕ) (hi : i < 105) :
    (∏ j : Fin 105, if ξ ^ j.val = ξ ^ i then g ^ w j.val else 1) = g ^ w i := by
  let a : Fin 105 := ⟨i, hi⟩
  have eq (j : Fin 105) : ξ ^ j.val = ξ ^ i ↔ j = a :=
    ⟨fun e => Fin.ext (h.pow_inj j.isLt hi e), fun e => e ▸ rfl⟩
  simp only [eq, Fintype.prod_ite_eq']
  rfl

private theorem one_mark (h : IsPrimitiveRoot ξ 105) (w : ℕ → ℕ) (g : G)
    (hx : x < 105) {y : ℕ} (hy : y < 105) :
    (∏ j : Fin 105, if ξ ^ y = (ξ ^ j.val)⁻¹ * ξ ^ x then g ^ w j.val else 1) /
    (∏ j : Fin 105, if ξ ^ y = ξ ^ j.val * ξ ^ x then g ^ w j.val else 1) =
      g ^ w ((x + 105 - y) % 105) / g ^ w ((y + 105 - x) % 105) := by
  have nz (i : ℕ) := pow_ne_zero i (h.ne_zero (by decide))
  have a (i : ℕ) : ξ ^ y = (ξ ^ i)⁻¹ * ξ ^ x ↔ ξ ^ i = ξ ^ ((x + 105 - y) % 105) := by
    rw [residue_power h _ hy, eq_div_iff (nz _), eq_inv_mul_iff_mul_eq₀ (nz _)]
  have b (i : ℕ) : ξ ^ y = ξ ^ i * ξ ^ x ↔ ξ ^ i = ξ ^ ((y + 105 - x) % 105) := by
    rw [residue_power h _ hx, eq_div_iff (nz _), eq_comm]
  simp only [a, b, power_weight h w g _ (Nat.mod_lt _ (by decide))]

private theorem site (h : IsPrimitiveRoot ξ 105) (small : ∀ i, D i < 105)
    (w : ℕ → ℕ) (g : G) (pos : 0 < n) (exp : g ^ n = 1) (word : Reads ξ x z) :
    (∏ j : Fin 105, (g ^ (marks ξ D).count ((ξ ^ j.val)⁻¹ * z)) ^ w j.val) /
    (∏ j : Fin 105, (g ^ (marks ξ D).count (ξ ^ j.val * z)) ^ w j.val) =
      g ^ coefficient n D w x := by
  unfold coefficient
  by_cases hx : x < 105
  · rw [ite_eq_left hx, scalar g pos exp]
    rw [Reads, ite_eq_left hx] at word
    subst z
    have point (a : ℂ) (j : Fin 105) :
        (g ^ (marks ξ D).count a) ^ w j.val =
          ∏ i, if ξ ^ D i = a then g ^ w j.val else 1 := by
      rw [marks, Interval.count_rowBag, occurrences, pow_right_comm, ← prod_const, prod_filter]
    simp only [point]
    rw [prod_comm, prod_comm (s := univ) (t := (univ : Finset (Fin d))),
      ← prod_div_distrib]
    simp only [one_mark h w g hx (small _), prod_div_distrib, prod_pow_eq_pow_sum]
  rw [ite_eq_right hx, pow_zero]
  rw [Reads, ite_eq_right hx] at word
  have out (a : ℂ) (ha : a ^ 105 = 1) : (marks ξ D).count (a * z) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hit
    rw [marks, rowBag] at hit
    obtain ⟨i, _, eq⟩ := Multiset.mem_map.mp hit
    have mem : (a * z) ^ 105 = 1 := eq ▸ letter_pow h.pow_eq_one
    apply word
    rwa [mul_pow, ha, one_mul] at mem
  have low (j : Fin 105) : (ξ ^ j.val) ^ 105 = 1 := letter_pow h.pow_eq_one
  have inv (j : Fin 105) : (ξ ^ j.val)⁻¹ ^ 105 = 1 := by rw [inv_pow, low, inv_one]
  simp [out _ (low _), out _ (inv _)]

variable [Fintype G] {A B : G → ℂ}

theorem read_equations (ho : Odd k) (three : 3 ∣ k) (pair : (A, B) ∈ legendrePairs k G)
    (zero : rowSum A = 0) (legal : AllLetters k (marks ξ D)) (small : ∀ i, D i < 105)
    (eq : rowSum B = (marks ξ D).sum ∨ rowSum B + (marks ξ D).sum = 0)
    (few : (powerImage 105 (rowBag B)).card ≤ 5) (h : IsPrimitiveRoot ξ 105)
    (t : Fin n ≃ G) (word : ∀ i, Reads ξ (W i) (B (t i))) : Equations D W t := by
  have size : n = Fintype.card G := (Fintype.card_fin n).symm.trans (Fintype.card_congr t)
  have pos : 0 < n := size.symm ▸ Fintype.card_pos
  have exp (g : G) : g ^ n = 1 := by rw [size, pow_card_eq_one]
  have base : AllLetters 105 (marks ξ D) :=
    letters_rowBag _ fun _ => letter_pow h.pow_eq_one
  intro w test
  have avg := companion_weight ho three pair zero legal base eq few h test exp
  unfold moment targets at avg
  simp only [div_pow, prod_div_distrib, ← prod_pow] at avg
  rw [div_eq_one] at avg
  simp only [← site h small w _ pos (exp _) (word _)]
  rw [prod_div_distrib, prod_comm,
    prod_comm (s := univ) (t := (univ : Finset (Fin 105)))]
  have comp (j : Fin 105) (z : ℂ) :
      (∏ x, (t x ^ (marks ξ D).count (z * B (t x))) ^ w j.val) =
      ∏ x, (x ^ (marks ξ D).count (z * B x)) ^ w j.val :=
    Equiv.prod_comp t (fun x => (x ^ (marks ξ D).count (z * B x)) ^ w j.val)
  simp only [comp]
  exact div_eq_one.mpr avg.symm

end ConductorDescent.SmallNorm.Time
