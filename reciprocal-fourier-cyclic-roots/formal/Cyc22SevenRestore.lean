module

public import Cyc22SevenGauss
public import Cyc22SevenDecode

/-!
# Recover the second omitted residue from the original signed dependence

No division by the singleton coefficient is needed to restore the column.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- This is the full relation after removing the singleton wave and common parity. -/
@[expose] noncomputable def residual (q : C22ProjectiveRoot) (M : Finset F)
    (y h : F) (A : F → ℂ) (B η : ℂ) (r : F) : ℂ :=
  η * majorityWave q M y h 1 A r + B * (ink r : ℂ)

/-- Contribution at the physical row x, extended by zero outside M. -/
@[expose] noncomputable def atRow (q : C22ProjectiveRoot) (M : Finset F)
    (y h : F) (A : F → ℂ) (η : ℂ) (x : F) : ℂ :=
  if x ∈ M then η * (11 * (A x * capWave q ((x-y)*h))) else 0

private theorem at_holes (q : C22ProjectiveRoot) (a : F) (ha : a ≠ 0) (f : F → ℂ)
    (hf : ∀ r : F, r ≠ 0 → r ≠ a → f r = 0) (u : F) :
    (∑ r : F, f r * capWave q (r*u)) = f 0 + f a * capWave q (a*u) := by
  calc
    _ = ∑ r ∈ ({0, a} : Finset F), f r * capWave q (r*u) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      have h₀ : r ≠ 0 := by intro e; exact hr (by simp [e])
      have h₁ : r ≠ a := by intro e; exact hr (by simp [e])
      rw [hf r h₀ h₁, zero_mul]
    _ = _ := by
      rw [Finset.sum_insert (show (0 : F) ∉ ({a} : Finset F) by simp [ha.symm]),
        Finset.sum_singleton, zero_mul, capWave_zero, mul_one]

/-- Exact two-hole identity for every majority coordinate, including omitted ones. -/
theorem two_hole_identity (q : C22ProjectiveRoot) (M : Finset F)
    (y h a : F) (ha : a ≠ 0) (A : F → ℂ) (B η : ℂ)
    (hv : ∀ r : F, r ≠ 0 → r ≠ a → residual q M y h A B η r = 0) (x : F) :
    atRow q M y h A η x + B * classPrice q (y-x) =
      residual q M y h A B η 0 + residual q M y h A B η a * capWave q (a*(y-x)) := by
  have hm : (∑ r : F, majorityWave q M y h 1 A r * capWave q (r*(y-x))) =
      if x ∈ M then 11 * (A x * capWave q ((x-y)*h)) else 0 := by
    simpa only [one_mul] using recover q M y h 1 one_ne_zero A x
  rw [← at_holes q a ha _ hv (y-x)]
  simp only [residual, add_mul, mul_assoc, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hm]
  by_cases hx : x ∈ M <;> simp [atRow, classPrice, hx]

private theorem different_arms (q : C22ProjectiveRoot) (y a i j : F)
    (ha : a ≠ 0) (hij : i ≠ j) :
    capWave q (a*(y-i)) ≠ capWave q (a*(y-j)) := by
  intro he
  let u := a*(y-i)
  let v := a*(y-j)
  have hn : u ≠ v := by
    intro h
    have e : y-i = y-j := mul_left_cancel₀ ha h
    apply hij
    calc
      _ = y-(y-i) := by ring
      _ = y-(y-j) := by rw [e]
      _ = _ := by ring
  have ho : capWave q (u-v) = 1 := by
    apply mul_right_cancel₀ (capWave_ne q v)
    rw [← capWave_add, sub_add_cancel, one_mul]
    exact he
  have hp (n : ℕ) : capWave q ((n : F)*(u-v)) = 1 := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, capWave_zero]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, capWave_add, ih, ho, one_mul]
  have hw (s : F) : capWave q (s*(u-v)) = 1 := by
    simpa only [ZMod.natCast_zmod_val] using hp s.val
  have hz := capWave_sum q (sub_ne_zero.mpr hn)
  norm_num [hw, show Fintype.card F = 11 from ZMod.card 11] at hz

/-- The candidate parent holds at a, not merely at some extra frequency. -/
theorem restore (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (y h a : F) (ha : a ≠ 0) (A : F → ℂ) (B η : ℂ)
    (hv : ∀ r : F, r ≠ 0 → r ≠ a → residual q M y h A B η r = 0) :
    residual q M y h A B η a = 0 := by
  obtain ⟨i, hi, j, hj, hij, he, _⟩ := repeated_class M hM y
  have ei := two_hole_identity q M y h a ha A B η hv i
  have ej := two_hole_identity q M y h a ha A B η hv j
  rw [atRow, ite_eq_right hi, (price_class_iff q _ _).mpr he] at ei
  rw [atRow, ite_eq_right hj] at ej
  have eq := add_left_cancel (ei.symm.trans ej)
  have en := different_arms q y a i j ha hij
  by_contra h
  exact en (mul_left_cancel₀ h eq)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
