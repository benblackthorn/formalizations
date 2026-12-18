module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Statements.Cycles
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.CycleIndexing
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Splitting a vanishing list into prime cycles

A cycle of prime length p contains its phase times each p-th root once.
Replacing the digit by that root gives the required bijection.
-/

public section

namespace ConductorDescent

/-- Every entry over a finite alphabet has a representative exponent in the
range from zero to one less than the order. -/
theorem row_exponents {ι : Type*} {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {W : ι → ℂ} (hW : IsRow m W) :
    ∃ e : ι → Fin m, ∀ x, W x = ζ ^ (e x).val := by
  choose e he hx using fun x => hζ.eq_pow_of_pow_eq_one (hW x)
  exact ⟨fun x => ⟨e x, he x⟩, fun x => (hx x).symm⟩

/-- A vanishing list of roots of prime-power order splits into cycles of the
underlying prime length, counting every occurrence. -/
theorem splits_of_prime_power_sum {ι : Type*} [Fintype ι] {p n h : ℕ} (hp : p.Prime)
    {W : ι → ℂ} (hW : IsRow (p ^ (n + 1)) W) (hz : ∑ x, W x = 0)
    (hc : Fintype.card ι = h * p) : SplitsIntoCycles h p W := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < p ^ (n + 1) := pow_pos hp.pos _
  have hζ := Complex.isPrimitiveRoot_exp _ hpos.ne'
  obtain ⟨e, he⟩ := row_exponents hζ hW
  simp_rw [he] at hz
  obtain ⟨k, c, f, _, hf⟩ :=
    prime_power_indexing hp hζ (fun x => (e x).val) (fun x => (e x).isLt) hz
  have hk := Fintype.card_congr f
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hc] at hk
  obtain rfl := Nat.mul_right_cancel hp.pos hk
  obtain ⟨b, hb⟩ := Interval.index_roots (hζ.pow hpos (pow_succ p n))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (p ^ (n + 1) : ℕ))
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hpos.ne'
  refine ⟨fun i => ζ ^ c i, fun i => by simp [norm_pow, hn],
    (Equiv.prodCongr (Equiv.refl _) b.symm).trans f, ?_⟩
  intro i z
  change W (f (i, b.symm z)) = _
  have hb' := hb (b.symm z)
  rw [b.apply_symm_apply] at hb'
  rw [he, hf, pow_add, pow_mul, hb']

end ConductorDescent
