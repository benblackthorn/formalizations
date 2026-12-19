module

import ConductorDescent.SmallNorm.FibreKeys
public import ConductorDescent.SmallNorm.FibreRead

/-!
# Contrasting a seventh-root coset with the principal coset

Reduce the two columns of differences modulo five. A second
reduction computes their differences from the corresponding
columns in the principal coset. The entries in each column
lie between zero and four.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

variable {f g u v : ℕ → ℕ} {a b c e : Counts} {m j : ℕ}

/-- Two reduced columns, with or without the added mark. -/
@[expose]
def pair (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.shl]
    column m (f 0) (f 1) + (column m (f 0) (f 2) <<< 81)

/-- Difference of two reduced columns, centred at two. -/
@[expose]
def difference (x y : ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.sub, NatOps.mul]
    reduce9 (x + 7 * units9 - y)

/-- The contrast of two pairs of columns. -/
@[expose]
def contrast (x y : ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.mod, NatOps.pow, NatOps.shr, NatOps.shl]
    difference (x % 2 ^ 81) (y % 2 ^ 81) + (difference (x >>> 81) (y >>> 81) <<< 81)

/-- Equality modulo five of the two pooled differences. -/
@[expose]
def Equal (a b c e : Counts) : Prop :=
  ∀ j, 1 ≤ j → j < 3 → ∀ r,
    (2 + a 0 r + b 0 r + c j r + e j r) % 5 =
      (a j r + b j r + c 0 r + e 0 r) % 5

/-- Individual digits of a column. -/
@[expose]
def digit (m : ℕ) (a : Counts) (j : ℕ) (r : Fin 9) : ℕ :=
  (12 + m + a 0 r - a j r) % 5

theorem column_eq (h : Reads a f) (hm : m ≤ 1) (hj : j < 3) :
    column m (f 0) (f j) = number 512 (digit m a j) := by
  have diff (r : Fin 9) : a j r ≤ 12 + m + a 0 r := by
    have := h.bound j hj r
    omega
  simp only [column, ← NatOps.add, ← NatOps.mul, ← NatOps.sub]
  rw [units9_eq, number_mul, h.represents 0 (by decide), h.represents _ hj,
    number_add, number_sub _ (fun r => by simpa using diff r)]
  simp only [mul_one]
  exact reduce9_eq (fun r => by have := h.bound 0 (by decide) r; omega)

theorem pair_eq (h : Reads a f) (hm : m ≤ 1) :
    pair m f = number 512 (digit m a 1) + (number 512 (digit m a 2) <<< 81) := by
  exact congrArg₂ (fun u v : ℕ => u + (v <<< 81))
    (column_eq h hm (by decide : 1 < 3)) (column_eq h hm (by decide : 2 < 3))

theorem low_pair (h : Reads a f) (hm : m ≤ 1) :
    pair m f % 2 ^ 81 = number 512 (digit m a 1) := by
  rw [pair_eq h hm, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (number_lt (b := 512) fun i => by unfold digit; omega)

theorem high_pair (h : Reads a f) (hm : m ≤ 1) :
    pair m f >>> 81 = number 512 (digit m a 2) := by
  have small : number 512 (digit m a 1) < 2 ^ 81 :=
    number_lt (b := 512) fun i => by unfold digit; omega
  rw [pair_eq h hm, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt small, zero_add]

theorem reduced (a c : Counts) (j : ℕ) :
    difference (number 512 (digit 1 a j)) (number 512 (digit 0 c j)) =
      number 512 (fun r => (digit 1 a j r + 7 - digit 0 c j r) % 5) := by
  simp only [difference, ← NatOps.add, ← NatOps.sub, ← NatOps.mul]
  rw [units9_eq, number_mul, number_add, number_sub _ (by
    intro r
    dsimp [digit]
    omega)]
  simp only [mul_one]
  exact reduce9_eq (fun r => by unfold digit; omega)

private theorem complementary (x : Reads a f) (y : Reads b g) (z : Reads c u)
    (s : Reads e v) (h : Equal a b c e) (lo : 1 ≤ j) (hi : j < 3) :
    difference (number 512 (digit 1 a j)) (number 512 (digit 0 c j)) +
      difference (number 512 (digit 1 b j)) (number 512 (digit 0 e j)) = top := by
  rw [reduced, reduced, number_add, top, units9_eq, number_mul]
  apply congrArg (number 512)
  funext r
  have := h j lo hi r
  have := x.bound j hi r
  have := y.bound j hi r
  have := z.bound j hi r
  have := s.bound j hi r
  simp only [digit]
  omega

theorem contrast_eq (x : Reads a f) (z : Reads c u) :
    contrast (pair 1 f) (pair 0 u) =
      difference (number 512 (digit 1 a 1)) (number 512 (digit 0 c 1)) +
      (difference (number 512 (digit 1 a 2)) (number 512 (digit 0 c 2)) <<< 81) :=
  congrArg₂ (fun p q : ℕ => p + (q <<< 81))
    (congrArg₂ difference (low_pair x le_rfl) (low_pair z (Nat.zero_le 1)))
    (congrArg₂ difference (high_pair x le_rfl) (high_pair z (Nat.zero_le 1)))

theorem contrast_sum (x : Reads a f) (y : Reads b g) (z : Reads c u)
    (s : Reads e v) (h : Equal a b c e) :
    contrast (pair 1 f) (pair 0 u) + contrast (pair 1 g) (pair 0 v) = both :=
  (congrArg₂ (· + ·) (contrast_eq x z) (contrast_eq y s)).trans
    (both_add (complementary x y z s h (by decide : 1 ≤ 1) (by decide))
      (complementary x y z s h (by decide : 1 ≤ 2) (by decide)))

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
