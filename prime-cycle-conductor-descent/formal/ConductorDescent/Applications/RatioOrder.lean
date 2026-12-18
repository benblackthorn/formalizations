module

public import ConductorDescent.Statements.Pairs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.DigitCounts
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Order of the ratio group

If two exponents differ modulo five, the quotient of the corresponding
letters generates the entire alphabet of five-power order. For a constant residue the common
phase must be treated separately.
-/

public section

namespace ConductorDescent

private theorem ratio_group_le {ι : Type*} {m : ℕ} {W : ι → ℂ} (hW : IsRow m W) :
    ratioGroup W ≤ rootsOfUnity m ℂ := by
  apply (Subgroup.closure_le _).mpr
  rintro z ⟨x, y, _, he⟩
  apply (mem_rootsOfUnity _ _).mpr
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, he, div_pow]
  change W x ^ m / W y ^ m = 1
  rw [show W x ^ m = 1 from hW x, show W y ^ m = 1 from hW y, div_one]

/-- The ratio conductor divides the order of any finite root alphabet
containing the row. -/
theorem conductor_dvd_alphabet {ι : Type*} {m : ℕ} [NeZero m] {W : ι → ℂ}
    (hW : IsRow m W) : rowConductor W ∣ m := by
  have h := Subgroup.card_dvd_of_le (ratio_group_le hW)
  rwa [Complex.card_rootsOfUnity] at h

/-- A single primitive ratio gives the full alphabet as the ratio group. -/
theorem conductor_of_primitive_ratio {ι : Type*} {m : ℕ} [NeZero m] {W : ι → ℂ}
    (hW : IsRow m W) {x y : ι} (hy : W y ≠ 0) (hp : IsPrimitiveRoot (W x / W y) m) :
    rowConductor W = m := by
  let z := Units.mk0 _ (hp.ne_zero (NeZero.ne _))
  have hz : IsPrimitiveRoot z m := IsPrimitiveRoot.coe_units_iff.mp hp
  have he : ratioGroup W = rootsOfUnity m ℂ := by
    refine le_antisymm (ratio_group_le hW) ?_
    rw [← hz.zpowers_eq, Subgroup.zpowers_le]
    exact Subgroup.subset_closure ⟨x, y, hy, rfl⟩
  rw [rowConductor, he, hp.card_rootsOfUnity]

/-- Distinct residues of two exponents give a primitive ratio and hence
the exact conductor at a power of five. -/
theorem conductor_of_distinct_digits {ι : Type*} {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) {W : ι → ℂ} (e : ι → Fin (5 ^ (n + 1)))
    (he : ∀ x, W x = ζ ^ (e x).val) {x y : ι}
    (hd : ((e x).val : ZMod 5) ≠ (e y).val) :
    rowConductor W = 5 ^ (n + 1) := by
  have hpos : 5 ^ (n + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hne := hζ.ne_zero hpos
  have hW : IsRow (5 ^ (n + 1)) W := by
    have hrow : W = powerRow ζ e := funext he
    rw [hrow]
    exact power_row_alphabet hζ e
  have hy : W y ≠ 0 := by rw [he]; exact pow_ne_zero _ hne
  apply conductor_of_primitive_ratio hW (x := x) hy
  let d := (e x).val + 5 ^ (n + 1) - (e y).val
  have hle : (e y).val ≤ (e x).val + 5 ^ (n + 1) := by omega
  have hdv : ¬ 5 ∣ d := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold d
    rw [Nat.cast_sub hle, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_pow_self 5 (Nat.succ_ne_zero n)), add_zero, sub_eq_zero]
    exact hd
  have hp : d.Coprime 5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hdv).symm
  have hx := hζ.pow_of_coprime d (hp.pow_right (n + 1))
  unfold d at hx
  rw [pow_sub₀ _ hne hle, pow_add, hζ.pow_eq_one, mul_one, ← div_eq_mul_inv] at hx
  rwa [he, he]

end ConductorDescent
