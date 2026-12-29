module

public import Cyc22AdjacentEvenMotion

/-! The order-ten slope/parity group on the original twenty-two labels. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter

/-- Rotation index modulo five and a parity choice. -/
abbrev Spin := ZMod 5 × ZMod 2

private theorem primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] primeFive

/-- Equality of representatives reflects equality of nontrivial modular classes. -/
theorem val_injective {n : ℕ} [NeZero n] :
    Function.Injective (fun r : ZMod n => r.val) := by
  intro x y h
  have he := congrArg (fun k : ℕ => (k : ZMod n)) h
  simpa only [ZMod.natCast_zmod_val] using he

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h : b.val < 2 := b.val_lt
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  rcases hb with hz | ho
  · left
    apply val_injective
    exact hz
  · right
    apply val_injective
    exact ho

theorem read_residue (i : Fin 22) : (c22OrbitResidue i).val = i.val % 11 := by
  change (i.val : ZMod 11).val = _
  rw [ZMod.val_natCast]

theorem read_bit (i : Fin 22) : (c22OrbitParity i).val = i.val % 2 := by
  change (i.val : ZMod 2).val = _
  rw [ZMod.val_natCast]

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement renaming c22OrbitSite_ext → crt_ext

/-- Power of three indexed by the rotation component. -/
@[expose] def slope (a : ZMod 5) : ZMod 11 := 3 ^ a.val

theorem slope_ne (a : ZMod 5) : slope a ≠ 0 :=
  pow_ne_zero _ (show (3 : ZMod 11) ≠ 0 by decide)

theorem slope_zero : slope 0 = 1 := by
  change (3 : ZMod 11) ^ (0 : ℕ) = 1
  rw [pow_zero]

theorem slope_one : slope 1 = 3 := by
  change (3 : ZMod 11) ^ (1 : ℕ) = 3
  rw [pow_one]

theorem slope_add (a b : ZMod 5) : slope (a + b) = slope a * slope b := by
  have h : (a + b).val = (a.val + b.val) % 5 := by
    have hc : ((a.val + b.val : ℕ) : ZMod 5) = a + b := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod 5 => z.val) hc.symm
  have h₅ : (3 : ZMod 11) ^ 5 = 1 := by decide
  unfold slope
  rw [h]
  calc
    _ = (3 : ZMod 11) ^ ((a.val + b.val) % 5 + 5 * ((a.val + b.val) / 5)) := by
      rw [pow_add, pow_mul, h₅, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div, pow_add]

/-- A nonzero class generates the entire prime additive group. -/
theorem scale_reach {a : ZMod 5} (ha : a ≠ 0) (x : ZMod 5) :
    ∃ n : ℕ, n • a = x := by
  refine ⟨(x / a).val, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha]

theorem slope_injective : Function.Injective slope := by
  intro a b h
  have e : slope (a - b) = 1 := by
    apply mul_right_cancel₀ (slope_ne b)
    rw [← slope_add, sub_add_cancel, one_mul, h]
  by_contra hab
  obtain ⟨n, hn⟩ := scale_reach (sub_ne_zero.mpr hab) 1
  have all (k : ℕ) : slope (k • (a - b)) = 1 := by
    induction k with
    | zero => rw [zero_smul, slope_zero]
    | succ k ih => rw [succ_nsmul, slope_add, ih, e, one_mul]
  have bad := all n
  rw [hn, slope_one] at bad
  exact (show (3 : ZMod 11) ≠ 1 by decide) bad

/-- Unit dilation by the chosen slope with no translation. -/
@[expose] noncomputable def spinMotion (a : ZMod 5) : C22OrbitMotion :=
  (Units.mk0 (slope a) (slope_ne a), 0)

/-- Action of the dilation and parity bit on one site. -/
@[expose] noncomputable def spinSite (s : Spin) (i : Fin 22) : Fin 22 :=
  c22OrbitMoveSite (spinMotion s.1) s.2 i

/-- Action of the same dilation and parity bit on a mask. -/
@[expose] noncomputable def turn (s : Spin) (U : Shore) : Shore :=
  c22OrbitMove (spinMotion s.1) s.2 U

theorem spinSite_residue (s : Spin) (i : Fin 22) :
    c22OrbitResidue (spinSite s i) = slope s.1 * c22OrbitResidue i := by
  rw [spinSite, c22OrbitMoveSite_residue]
  exact add_zero _

theorem spinSite_bit (s : Spin) (i : Fin 22) :
    c22OrbitParity (spinSite s i) = c22OrbitParity i + s.2 :=
  c22OrbitMoveSite_parity _ _ _

theorem spinSite_zero (i : Fin 22) : spinSite 0 i = i := by
  apply crt_ext
  · rw [spinSite_residue]
    change slope 0 * c22OrbitResidue i = c22OrbitResidue i
    rw [slope_zero, one_mul]
  · rw [spinSite_bit]
    exact add_zero _

theorem spinSite_add (s t : Spin) (i : Fin 22) :
    spinSite (s + t) i = spinSite s (spinSite t i) := by
  apply crt_ext
  · rw [spinSite_residue, spinSite_residue, spinSite_residue]
    change slope (s.1 + t.1) * c22OrbitResidue i = _
    rw [slope_add, mul_assoc]
  · rw [spinSite_bit, spinSite_bit, spinSite_bit]
    change c22OrbitParity i + (s.2 + t.2) = c22OrbitParity i + t.2 + s.2
    rw [add_assoc, add_comm s.2 t.2]

theorem mem_turn (s : Spin) (U : Shore) (j : Fin 22) :
    j ∈ turn s U ↔ ∃ i ∈ U, spinSite s i = j := by
  unfold turn c22OrbitMove
  exact Finset.mem_map

theorem turn_card (s : Spin) (U : Shore) : (turn s U).card = U.card :=
  c22OrbitMove_card _ _ _

theorem turn_zero (U : Shore) : turn 0 U = U := by
  apply Finset.ext
  intro j
  rw [mem_turn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [spinSite_zero]
    exact hi
  · exact fun hj => ⟨j, hj, spinSite_zero j⟩

theorem turn_add (s t : Spin) (U : Shore) : turn (s + t) U = turn s (turn t U) := by
  apply Finset.ext
  intro j
  simp only [mem_turn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨spinSite t i, ⟨i, hi, rfl⟩, (spinSite_add s t i).symm⟩
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, spinSite_add s t i⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
