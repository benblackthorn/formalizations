module

public import ConductorDescent.SmallNorm.TernaryScreen
public import ConductorDescent.SmallNorm.TernaryForms

/-!
# Exact comparison of lag profiles

An entry in the catalogue retains every occurrence. The stored
order is the order of reading. A shift in the ten lag positions
becomes multiplication by a power of the radix, modulo the
radix to the tenth power minus one.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Ten.Fibre Fin.CommRing

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {k : ℕ}

/-- Reading order of the eleven occurrence indices with the two anchors restored. -/
@[expose]
def Item.sites (x : Item) : Fin 11 → ℕ :=
  ![0, 1, x.a, x.b, x.c, x.d, x.e, x.f, x.g, x.h, x.i]

/-- The symbol at an ordinary time position. -/
@[expose]
def Item.atSite (x : Item) (i : Fin 11) :=
  valueAt x.n x.k (x.sites (reading.symm i))

theorem Candidate.sites (c : Candidate A) (i : Fin 11) :
    c.item.sites i = (c.p i).val := by
  fin_cases i
  · exact congrArg Fin.val c.zero.symm
  · exact congrArg Fin.val c.one.symm
  all_goals rfl

theorem Candidate.site_eq (c : Candidate A) (i : Fin 11) :
    fromSite c.e c.x A i = symbol c.z c.w c.H (c.item.atSite i) := by
  rw [c.at_time, Item.atSite, c.sites]
  rfl

/-- A matrix read in the order of the catalogue. -/
@[expose]
def Item.read (x : Item) (M : ℕ → ℕ → ℕ) :=
  raw10 (pairTerm M) 0 1 x.a x.b x.c x.d x.e x.f x.g x.h x.i

theorem Candidate.read (c : Candidate A) (M : ℕ → ℕ → ℕ) :
    c.item.read M = number 16384 (Ternary.count M c.p) := by
  rw [raw_eq, c.zero, c.one]
  rfl

/-- The principal comparison before applying the rotation invariant. -/
@[expose]
def Item.pulse (x : Item) := encode (x.read (matrix x.n x.k 0)) 1

/-- Pack the ten shifted residues of a profile in base 2¹⁴. -/
@[expose]
def bundle (P : Profile) := number 16384 (digit ∘ P)

variable [Fintype G]

theorem Candidate.pulse (c : Candidate A) (hk : k ≠ 0) (row : IsRow k A) :
    c.item.pulse = bundle (Ternary.pulse A c.e c.z c.w) := by
  rw [Item.pulse, c.read]
  have eq := c.packed hk row 0
  simp only [weighted_main] at eq
  exact eq

/-- Rotate the packed profile by adding the shift to each lag index modulo ten. -/
@[expose]
def spin (x : ℕ) (j : Fin 10) := x * 16384 ^ j.val % modulus

/-- Packed value with ten digits equal to six, the sum for opposite profiles. -/
@[expose]
def ceiling : ℕ := 6 * ones

theorem bundle_lt (P : Profile) : bundle P < modulus := by
  have le : bundle P ≤ ceiling := by
    rw [bundle, ceiling, ones_eq, number_mul, number, number]
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    rw [Function.comp_apply, mul_one]
    exact Nat.le_of_lt_succ (ZMod.val_lt _)
  exact le.trans_lt (by decide)

theorem spin_eq (P : Profile) (j : Fin 10) :
    spin (bundle P) j = bundle (fun i => P (i - j)) := by
  let Q : Profile := fun i => P (i - j)
  have val (R : Profile) :
      (bundle R : Residue) = ∑ i, radix ^ i.val * (digit (R i) : Residue) := by
    simp only [bundle, number, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Function.comp_apply]
    rfl
  have eq : (bundle P : Residue) * radix ^ j.val = (bundle Q : Residue) := by
    rw [val, val, ← Equiv.sum_comp (Equiv.addRight j) (fun i =>
      radix ^ i.val * (digit (Q i) : Residue)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have exp : radix ^ (i + j).val = radix ^ i.val * radix ^ j.val := by
      rw [Fin.val_add, ← pow_eq_pow_mod (i.val + j.val) radix_ten, pow_add]
    rw [Equiv.coe_addRight, exp, show Q (i + j) = P i by simp [Q]]
    ring
  rw [spin, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow,
    show ((16384 : ℕ) : Residue) = radix from rfl, eq, ZMod.val_natCast,
    Nat.mod_eq_of_lt (bundle_lt Q)]

/-- The offset j is measured from the first clock to the second. -/
@[expose]
def Aligned (P Q : Profile) (j : Fin 10) : Prop := ∀ i, P i + Q (i + j) = 0

theorem Aligned.keys {P Q : Profile} {j : Fin 10} (a : Aligned P Q j) (s : Fin 10) :
    spin (bundle P) (s + j) + spin (bundle Q) s = ceiling := by
  rw [spin_eq, spin_eq, bundle, bundle, number_add, ceiling, ones_eq, number_mul]
  apply congrArg (number 16384)
  funext i
  simp only [Function.comp_apply, mul_one]
  have e := a (i - (s + j))
  rw [show i - (s + j) + j = i - s by abel] at e
  rw [eq_neg_of_add_eq_zero_left e, digit_neg]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
