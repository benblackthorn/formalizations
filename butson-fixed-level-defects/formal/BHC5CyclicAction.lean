module

public import BHC5ClockTrace
public import BHC5SignedDecay
public import BHC5TracePeak
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fintype.Card

public section

/-! A cyclic group of order q acting by actual powers of the signed
Fourier rectangle. Both the arithmetic of the trace and faithfulness are
proved before any closed seed group or probability measure is used. -/

noncomputable section
namespace Butson.SheetMeasure.Partial

/-- Additive residues modulo `q` written as a multiplicative group of Fourier powers. -/
abbrev Cycle (q : ℕ) := Multiplicative (ZMod q)
/-- Generator corresponding to increment by one modulo `q`. -/
def step (q : ℕ) : Cycle q := Multiplicative.ofAdd (1 : ZMod q)

variable {q : ℕ} [NeZero q] {ξ : ℂ}

theorem same_power (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0) (s t : ℕ) :
    T q ξ ^ s = T q ξ ^ t ↔ (s : ZMod q) = (t : ZMod q) := by
  constructor
  · intro e
    let w : ZMod q → ZMod q → ℂ := fun a _ => if a = (s : ZMod q) then 1 else 0
    have agree : packed (synth ξ (shift (s : ZMod q) w)) =
        packed (synth ξ (shift (t : ZMod q) w)) := by
      rw [← clock_act hz hq, ← clock_act hz hq, e]
    have pair : synth ξ (shift (s : ZMod q) w) = synth ξ (shift (t : ZMod q) w) := by
      funext i j
      exact congrFun agree (i,j)
    have f := congrArg (analyze ξ) pair
    rw [analyze_synth hz hq, analyze_synth hz hq] at f
    have b := congrFun (congrFun f 0) 1
    by_contra bad
    simp [shift, w, Ne.symm bad] at b
  · intro e
    apply Matrix.mulVec_injective
    funext v
    let f := fun a b : ZMod q => v (a,b)
    have compare : (T q ξ ^ s).mulVec (packed (synth ξ (analyze ξ f))) =
        (T q ξ ^ t).mulVec (packed (synth ξ (analyze ξ f))) := by
      rw [clock_act hz hq, clock_act hz hq, e]
    rw [synth_analyze hz hq] at compare
    exact compare

/-- Represent the cyclic factor by powers of its Berezin matrix. -/
def action (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0) :
    Cycle q →* Matrix (Sites q) (Sites q) ℂ where
  toFun x := T q ξ ^ x.toAdd.val
  map_one' := by
    change T q ξ ^ (1 : Cycle q).toAdd.val = 1
    rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' := by
    intro x y
    change T q ξ ^ (x * y).toAdd.val = T q ξ ^ x.toAdd.val * T q ξ ^ y.toAdd.val
    rw [← pow_add]
    apply (same_power hz hq _ _).mpr
    rw [ZMod.natCast_zmod_val, toAdd_mul,
      Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem action_step (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0) :
    action hz hq (step q) = T q ξ := by
  change T q ξ ^ (step q).toAdd.val = T q ξ
  refine ((same_power hz hq _ 1).mpr ?_).trans (pow_one _)
  rw [ZMod.natCast_zmod_val, step, toAdd_ofAdd, Nat.cast_one]

theorem cover (x : Cycle q) : ∃ s : ℕ, s < q ∧ step q ^ s = x := by
  refine ⟨x.toAdd.val, ZMod.val_lt _, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_pow, step, toAdd_ofAdd,
    nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem exact_clock (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0) :
    Clock (step q) q (fun t => meanTrace (action hz hq t)) := by
  refine ⟨?_, cover, ?_⟩
  · let : Fintype (Cycle q) := Fintype.ofEquiv (ZMod q) Multiplicative.ofAdd
    rw [Nat.card_eq_fintype_card, Fintype.card_congr
      (Multiplicative.toAdd : Cycle q ≃ ZMod q), ZMod.card]
  · intro s _
    have dim : (Fintype.card (Sites q) : ℂ) = (q : ℂ) ^ 2 := by
      change (Fintype.card (ZMod q × ZMod q) : ℂ) = _
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two]
    rw [map_pow, action_step, meanTrace, raw_trace hz hq, dim,
      mul_comm ((q : ℂ) ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ hq)]

end Butson.SheetMeasure.Partial
end
