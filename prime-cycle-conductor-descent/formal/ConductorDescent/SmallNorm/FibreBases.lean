module

public import ConductorDescent.SmallNorm.FibreKeys

/-!
# Reading symbols in their cosets

A word consists of a coset number and a residue modulo three at
each site. For a ratio in a specified coset, the two residues
determine which of the three powers is obtained. The calculation
does not depend on the orders of the coset representatives.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary Finset ConductorDescent.Interval

variable {k m w l : ℕ} {H : ℕ → ℂ} {U : Fin 10 → ℂ} {q : ℂ}

/-- Representatives of the occupied cosets. -/
structure Bases (k m : ℕ) (H : ℕ → ℂ) : Prop where
  odd : Odd k
  pos : 1 ≤ m
  bound : m ≤ 4
  root : ∀ i, i < m → H i ∈ roots k
  separate : ∀ i j, i < m → j < m → (H i) ^ 3 = (H j) ^ 3 → i = j

theorem Bases.ne (b : Bases k m H) {i : ℕ} (hi : i < m) : H i ≠ 0 :=
  letter_ne_zero b.odd.pos.ne' (b.root _ hi)

/-- Decode one symbol. -/
@[expose]
noncomputable def letter (H : ℕ → ℂ) (i : ℕ) : ℂ := H (i / 3) * root 3 ^ (i % 3)

/-- The symbols of the word at the ten numbered sites. -/
@[expose]
def Spells (m : ℕ) (H : ℕ → ℂ) (U : Fin 10 → ℂ) (w : ℕ) : Prop :=
  ∀ i, Time.digit w i.val < 3 * m ∧ U i = letter H (Time.digit w i.val)

/-- Lookup specification for a ratio and a matching of cosets. -/
@[expose]
def Selection (m : ℕ) (H : ℕ → ℂ) (q : ℂ) (l : ℕ) : Prop :=
  ∀ i j a, i < m → j < m → a < 3 →
    (slot l i = 3 * j + a ↔ H i * root 3 ^ a = q * H j)

theorem prim : IsPrimitiveRoot (root 3) 3 := root_primitive 3 (by decide)

theorem period (n : ℕ) : root 3 ^ n = root 3 ^ (n % 3) :=
  pow_eq_pow_mod _ prim.pow_eq_one

theorem period_cube (n : ℕ) : (root 3 ^ n) ^ 3 = 1 := letter_pow prim.pow_eq_one

theorem letter_cube (H : ℕ → ℂ) (i : ℕ) : letter H i ^ 3 = H (i / 3) ^ 3 := by
  rw [letter, mul_pow, period_cube, mul_one]

theorem phase_equal {i j : ℕ} (eq : root 3 ^ i = root 3 ^ j) : i % 3 = j % 3 := by
  rw [period i, period j] at eq
  exact prim.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) eq

theorem letter_unit (b : Bases k m H) {i : ℕ} (hi : i < 3 * m) :
    letter H i * star (letter H i) = 1 := by
  have u := Wave.mul_star b.odd (b.root (i / 3) (by omega))
  have v := Wave.mul_star (by decide : Odd 3) (letter_pow (j := i % 3) prim.pow_eq_one)
  rw [letter, star_mul', mul_mul_mul_comm, u, v, one_mul]

theorem Spells.small (s : Spells m H U w) (b : Bases k m H) : Small w :=
  fun i => (s i).1.trans_le (by have := b.bound; omega)

/-- The four possible self matches. -/
@[expose]
def identityCode : ℕ := 13 * (3 + 13 * (6 + 13 * 9))

theorem identity_selection (b : Bases k m H) : Selection m H 1 identityCode := by
  intro i j a hi hj ha
  have code : slot identityCode i = 3 * i :=
    (by decide : ∀ i : Fin 4, slot identityCode i.val = 3 * i.val)
      ⟨i, hi.trans_le b.bound⟩
  rw [code, one_mul]
  constructor
  · intro e
    rw [show a = 0 by omega, pow_zero, mul_one, show i = j by omega]
  intro eq
  have same := congrArg (· ^ 3) eq
  rw [mul_pow, period_cube, mul_one] at same
  have ij := b.separate _ _ hi hj same
  subst j
  have ph := phase_equal (mul_left_cancel₀ (b.ne hi)
    (eq.trans (show H i = H i * root 3 ^ 0 by simp)))
  omega

theorem identity_gather (p j : ℕ) (hj : j < 3) : gather p identityCode j = loops p j := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> rfl

private theorem phase (b : Bases k m H)
    {x y z : ℕ} (hx : x < 3 * m) (hy : y < 3 * m) (hz : z < 3) :
    letter H x * star (letter H y) = q * root 3 ^ z ↔
      H (x / 3) * root 3 ^ ((x + 15 - y - z) % 3) = q * H (y / 3) := by
  have low := b.bound
  have nz : letter H y ≠ 0 := by
    intro e
    have unit := letter_unit b hy
    rw [e, zero_mul] at unit
    exact zero_ne_one unit
  rw [← mul_left_inj' nz, mul_assoc, mul_comm (star _), letter_unit b hy, mul_one]
  have ne : root 3 ^ (z + y % 3) ≠ 0 :=
    pow_ne_zero _ (letter_ne_zero (by decide : 3 ≠ 0) prim.pow_eq_one)
  conv_rhs =>
    rw [← mul_left_inj' ne, mul_assoc (H _), ← pow_add,
      period ((x + 15 - y - z) % 3 + (z + y % 3)),
      show ((x + 15 - y - z) % 3 + (z + y % 3)) % 3 = x % 3 by omega]
  rw [letter, letter, pow_add, mul_mul_mul_comm q]

theorem points (b : Bases k m H) (s : Selection m H q l)
    {x y z : ℕ} (hx : x < 3 * m) (hy : y < 3 * m) (hz : z < 3) :
    letter H x * star (letter H y) = q * root 3 ^ z ↔
      slot l (x / 3) < 12 ∧
      address (x / 3) (slot l (x / 3) / 3) ((slot l (x / 3) + z) % 3) = edgeCode x y := by
  rw [phase b hx hy hz, ← s _ _ _ (by omega) (by omega) (Nat.mod_lt _ (by decide))]
  have low := b.bound
  unfold edgeCode address
  omega

end ConductorDescent.SmallNorm.Time.Ten.Fibre
