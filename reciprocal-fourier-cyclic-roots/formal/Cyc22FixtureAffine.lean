module

public import Cyc22L198Forms
public import Cyc22FixtureNine
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/- Independent time/frequency relabelling. No assumption that an
arbitrary same-rank pair comes from this orbit. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport

open scoped Matrix

export RF.CyclicRootRoles.At22 (G)
/-- Ordered nine-site tuple in the cyclic group. -/
abbrev Nine := Fin 9 → G

variable {K : Type} [Field K]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Fourier matrix at two ordered lists of nine residues. -/
@[expose]
def table (q : K) (X : I → G) (Y : J → G) : Matrix I J K :=
  Matrix.of fun i j => q ^ ((X i).val * (Y j).val)

theorem periodic {z : K} {n : ℕ} (h : z ^ n = 1) (a : ℕ) :
    z ^ (a % n) = z ^ a := by
  calc
    _ = z ^ (a % n) * z ^ (n * (a / n)) := by
      rw [pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [← pow_add, Nat.mod_add_div]

private theorem exponent {q : K} (h : q ^ 22 = 1) (x y : G) :
    q ^ (x*y).val = q ^ (x.val*y.val) := by
  rw [ZMod.val_mul, periodic h]

private theorem plus {q : K} (h : q ^ 22 = 1) (x y : G) :
    q ^ (x+y).val = q ^ x.val * q ^ y.val := by
  rw [ZMod.val_add, periodic h, pow_add]

theorem change_root {q : K} (hq : IsPrimitiveRoot q 22)
    (d e : G) (de : d * e = 1) : IsPrimitiveRoot (q ^ d.val) 22 := by
  have back : (q ^ d.val) ^ e.val = q := by
    rw [← pow_mul, ← exponent hq.pow_eq_one d e, de,
      show (1 : G).val = 1 by decide, pow_one]
  have power : (q ^ d.val) ^ 22 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) power ?_
  intro k hk hk22 bad
  have h : q ^ k = q ^ 0 := by
    calc
      _ = ((q ^ d.val) ^ e.val) ^ k := by rw [back]
      _ = _ := by rw [← pow_mul, Nat.mul_comm e.val k, pow_mul, bad, one_pow, pow_zero]
  have eq := hq.pow_inj hk22 (by decide : 0 < 22) h
  omega

/-- Exact two-sided diagonal gauges; both offsets live in ZMod 22. -/
theorem cell {q : K} (h : q ^ 22 = 1) (a b c d x y : G) :
    q ^ ((a*x+c).val * (b*y+d).val) =
      q ^ (a*x*d+c*d).val * (q ^ (a*b).val) ^ (x.val * y.val) *
      q ^ (c*b*y).val := by
  have hx : (q ^ (a*b).val) ^ 22 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
  have s : (a*x+c)*(b*y+d) = (a*x*d+c*d)+(a*b)*(x*y)+c*b*y := by ring
  rw [← exponent h (a*x+c) (b*y+d), s, plus h _ (c*b*y),
      plus h (a*x*d+c*d) ((a*b)*(x*y)), exponent h (a*b) (x*y),
      pow_mul q (a*b).val (x*y).val, exponent hx x y]

omit [Fintype I] in
private theorem columns (M N : Matrix I J K) (g : J → K)
    (h : ∀ i j, N i j = M i j * g j) : N.rank ≤ M.rank := by
  classical
  let D : Matrix J J K := Matrix.of fun i j => if i = j then g j else 0
  have eq : N = M * D := by
    apply Matrix.ext
    intro i j
    rw [h, Matrix.mul_apply, Finset.sum_eq_single j]
    · change M i j * g j = M i j * (if j = j then g j else 0)
      rw [ite_eq_left rfl]
    · intro k _ hk
      have z : D k j = 0 := ite_eq_right hk
      rw [z, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [eq]
  exact Matrix.rank_mul_le_left _ _

variable {I' J' : Type} [Fintype I'] [Fintype J']

omit [Fintype I] in
private theorem bound (M : Matrix I J K) (N : Matrix I' J' K)
    (p : I' → I) (s : J' → J) (f : I' → K) (g : J' → K)
    (h : ∀ i j, N i j = f i * M (p i) (s j) * g j) : N.rank ≤ M.rank := by
  let L := M.submatrix p s
  let H : Matrix I' J' K := Matrix.of fun i j => f i * L i j
  have le : H.rank ≤ L.rank := by
    rw [← Matrix.rank_transpose H, ← Matrix.rank_transpose L]
    apply columns Lᵀ Hᵀ f
    intro j i
    exact mul_comm (f i) (L i j)
  exact (columns H N g h).trans (le.trans (Matrix.rank_submatrix_le M p s))

theorem scaled (M : Matrix I J K) (N : Matrix I' J' K)
    (p : I' ≃ I) (s : J' ≃ J) (f : I' → K) (g : J' → K)
    (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (h : ∀ i j, N i j = f i * M (p i) (s j) * g j) : N.rank = M.rank := by
  refine Nat.le_antisymm (bound M N p s f g h) ?_
  apply bound N M p.symm s.symm (fun i => (f (p.symm i))⁻¹)
    (fun j => (g (s.symm j))⁻¹)
  intro i j
  rw [h, p.apply_symm_apply, s.apply_symm_apply]
  let x := f (p.symm i)
  let y := g (s.symm j)
  change M i j = x⁻¹ * (x * M i j * y) * y⁻¹
  have nx : x ≠ 0 := hf _
  have ny : y ≠ 0 := hg _
  rw [mul_assoc x, ← mul_assoc x⁻¹, inv_mul_cancel₀ nx, one_mul,
    mul_assoc, mul_inv_cancel₀ ny, mul_one]

/-- p and s enumerate the new physical labels using the old order.
The old ticket is used at the conjugate primitive root, never at
a silently substituted row set. -/
theorem affine_rank {q : K} (hq : IsPrimitiveRoot q 22) (X Y : Nine)
    (R : I → G) (S : J → G) (p : I ≃ Fin 9) (s : J ≃ Fin 9)
    (a b c d e : G) (unit : a*b*e = 1)
    (hr : ∀ i, R i = a * X (p i) + c)
    (hs : ∀ j, S j = b * Y (s j) + d)
    (ticket : ∀ z : K, IsPrimitiveRoot z 22 → (table z X Y).rank = 8) :
    (table q R S).rank = 8 := by
  have nz : q ≠ 0 := by
    intro h
    have w := hq.pow_eq_one
    rw [h, zero_pow (by decide : 22 ≠ 0)] at w
    exact zero_ne_one w
  let f : I → K := fun i => q ^ (a * X (p i) * d + c*d).val
  let g : J → K := fun j => q ^ (c*b * Y (s j)).val
  refine Eq.trans ?_ (ticket _ (change_root hq (a*b) e unit))
  apply scaled _ _ p s f g (fun _ => pow_ne_zero _ nz) (fun _ => pow_ne_zero _ nz)
  intro i j
  change q ^ ((R i).val * (S j).val) =
    f i * (q ^ (a*b).val) ^ ((X (p i)).val * (Y (s j)).val) * g j
  rw [hr, hs]
  exact cell hq.pow_eq_one a b c d (X (p i)) (Y (s j))

/-- The signed codec for any literal order, not a lookup by rank. -/
@[expose]
def packed (X Y : Nine) : Matrix (Fin 9) (Fin 9) Mark :=
  Matrix.of fun i j => mark ((X i).val * (Y j).val)

open Cyc22.Eleven.Fixture renaming cast_sign → exponent_sign

theorem sample_table (X Y : Nine) (q : K) (h : (-q) ^ 11 = 1) :
    sample (packed X Y) (-q) = table q X Y := by
  apply Matrix.ext
  intro i j
  let a := (X i).val * (Y j).val
  change (((mark a).sign : ℤ) : K) * (-q) ^ (a % 11) = q ^ a
  rw [exponent_sign, periodic h a, ← mul_pow, neg_one_mul, neg_neg]

end Cyc22.Eleven.Fixture.Transport
end
