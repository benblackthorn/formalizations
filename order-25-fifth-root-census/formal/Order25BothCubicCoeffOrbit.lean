module

public import Order25CrossedAffineData

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.SetTheory.Cardinal.Finite
import Order25LinesStatement
import Mathlib.Tactic.Ring

/-! Count the coefficient triples obtained by affine substitutions when both cubic terms occur.
-/

public section

namespace LegendrePairs.Order25.FifthCensus.SparseCoefficientOrbit
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale renaming
  Triple → Coeff

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Transform the three sparse coefficients by independent affine substitutions in s and k. -/
@[expose] def movedCoeffs (u v : (ZMod 5)ˣ) (x y : ZMod 5) (p : Coeff) : Coeff :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  let U : ZMod 5 := u
  let V : ZMod 5 := v
  (U^2 * V^2 * (a + 3*b*x + 3*c*y), U^3 * V^2 * b, U^2 * V^3 * c)

/-- The coefficient triples obtained by the two affine substitutions with nonzero slopes. -/
abbrev CoeffOrbit (p : Coeff) :=
  {q : Coeff // ∃ (u v : (ZMod 5)ˣ) (x y : ZMod 5), movedCoeffs u v x y p = q}

private theorem fifth_unit_pow (z : ZMod 5) (hz : z ≠ 0) : z ^ 4 = 1 :=
  (show ∀ z : ZMod 5, z ≠ 0 → z ^ 4 = 1 by decide) z hz

private theorem both_hit (a b c : ZMod 5) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ (u v : (ZMod 5)ˣ) (x y : ZMod 5), movedCoeffs u v x y (0, 1, 1) = (a, b, c) := by
  let U : ZMod 5 := b^3 * c^2
  let V : ZMod 5 := b^2 * c^3
  have hU : U ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc)
  have hV : V ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc)
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have hd : 3 * (U^2 * V^2) ≠ 0 :=
    mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ hU) (pow_ne_zero _ hV))
  have ha : U^2 * V^2 * (3 * (a / (3 * (U^2 * V^2)))) = a := by
    calc
      _ = (a / (3 * (U^2 * V^2))) * (3 * (U^2 * V^2)) := by ring
      _ = a := div_mul_cancel₀ _ hd
  have hB : U^3 * V^2 = b := by
    calc
      _ = (b^4)^3 * b * (c^4)^3 := by dsimp [U, V]; ring
      _ = b := by simp [fifth_unit_pow b hb, fifth_unit_pow c hc]
  have hC : U^2 * V^3 = c := by
    calc
      _ = (b^4)^3 * (c^4)^3 * c := by dsimp [U, V]; ring
      _ = c := by simp [fifth_unit_pow b hb, fifth_unit_pow c hc]
  refine ⟨Units.mk0 U hU, Units.mk0 V hV, a / (3 * (U^2 * V^2)), 0, ?_⟩
  change (U^2 * V^2 * (0 + 3 * 1 * (a / (3 * (U^2 * V^2))) + 3 * 1 * 0),
          U^3 * V^2 * 1, U^2 * V^3 * 1) = (a, b, c)
  simpa only [mul_one, mul_zero, zero_add, add_zero] using
    (show (U^2 * V^2 * (3 * (a / (3 * (U^2 * V^2)))), U^3 * V^2, U^2 * V^3)
        = (a, b, c) from Prod.ext ha (Prod.ext hB hC))

private theorem hit_nonzero {q : Coeff}
    (h : ∃ (u v : (ZMod 5)ˣ) (x y : ZMod 5), movedCoeffs u v x y (0, 1, 1) = q) :
    q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 := by
  obtain ⟨u, v, x, y, e⟩ := h
  have hb : (u : ZMod 5)^3 * (v : ZMod 5)^2 = q.2.1 := by
    simpa only [movedCoeffs, mul_one] using congrArg (fun z : Coeff => z.2.1) e
  have hc : (u : ZMod 5)^2 * (v : ZMod 5)^3 = q.2.2 := by
    simpa only [movedCoeffs, mul_one] using congrArg (fun z : Coeff => z.2.2) e
  exact ⟨hb ▸ mul_ne_zero (pow_ne_zero _ (Units.ne_zero u)) (pow_ne_zero _ (Units.ne_zero v)),
    hc ▸ mul_ne_zero (pow_ne_zero _ (Units.ne_zero u)) (pow_ne_zero _ (Units.ne_zero v))⟩

private def bothEquiv : CoeffOrbit (0, 1, 1) ≃ ZMod 5 × (ZMod 5)ˣ × (ZMod 5)ˣ where
  toFun q :=
    ⟨q.val.1, Units.mk0 q.val.2.1 (hit_nonzero q.property).1,
      Units.mk0 q.val.2.2 (hit_nonzero q.property).2⟩
  invFun p :=
    ⟨(p.1, (p.2.1 : ZMod 5), (p.2.2 : ZMod 5)),
      both_hit p.1 _ _ (Units.ne_zero p.2.1) (Units.ne_zero p.2.2)⟩
  left_inv q := by
    apply Subtype.ext
    rcases q with ⟨⟨a, b, c⟩, h⟩
    rfl
  right_inv p := Prod.ext rfl (Prod.ext (Units.ext rfl) (Units.ext rfl))

theorem both_cubic_coeff_orbit_card : Nat.card (CoeffOrbit (0, 1, 1)) = 80 := by
  have hF : Nat.card (ZMod 5) = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hU : Nat.card (ZMod 5)ˣ = 4 := by rw [Nat.card_units, hF]
  simp only [Nat.card_congr bothEquiv, Nat.card_prod, hF, hU]

end LegendrePairs.Order25.FifthCensus.SparseCoefficientOrbit
