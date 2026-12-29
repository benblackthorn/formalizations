module

public import BHPrimeFiveFact
public import BHT10PrimePayload
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- The parameter equivalence is rational-linear on physical matrices. -/
noncomputable section

namespace BHT10.Rational

variable {p : ℕ} [Fact p.Prime]

omit [Fact (Nat.Prime p)] in
theorem edge_add (X Y : Board p) (s : Bool) : edge (plusQ (X+Y) s) =
    edge (plusQ X s) + edge (plusQ Y s) := by
  apply Prod.ext <;> funext i <;> simp [edge, plusQ] <;> ring

omit [Fact (Nat.Prime p)] in
theorem edge_scale (t : ℚ) (X : Board p) (s : Bool) : edge (plusQ (t • X) s) =
    t • edge (plusQ X s) := by
  apply Prod.ext <;> funext i <;> simp [edge, plusQ, smul_eq_mul] <;> ring

theorem knob_add (X Y : Board p) : knob (minusQ (X+Y) false) =
    knob (minusQ X false) + knob (minusQ Y false) := by
  apply Prod.ext
  · funext i
    simp [knob, minusQ]; ring
  · simp [knob, minusQ]; ring

theorem knob_scale (t : ℚ) (X : Board p) : knob (minusQ (t • X) false) =
    t • knob (minusQ X false) := by
  apply Prod.ext
  · funext i
    simp [knob, minusQ, smul_eq_mul]; ring
  · simp [knob, minusQ, smul_eq_mul]; ring

/-- Rational tangent coordinates consisting of two additive margins and one difference profile. -/
def rationalChart (hp : 5 ≤ p) : physical p ≃ₗ[ℚ] Payload p where
  toFun X := readBoard X.val
  invFun v := ⟨assemble v, member v⟩
  left_inv X := Subtype.ext (assemble_parse hp X.val X.property)
  right_inv := parse_assemble
  map_add' X Y := Prod.ext
    (Prod.ext (edge_add X.val Y.val false) (edge_add X.val Y.val true))
    (knob_add X.val Y.val)
  map_smul' t X := Prod.ext
    (Prod.ext (edge_scale t X.val false) (edge_scale t X.val true))
    (knob_scale t X.val)

theorem knob_finrank (p : ℕ) [Fact p.Prime] : Module.finrank ℚ (Knob p) = p+1 := by
  unfold Knob
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ZMod.card]
  simp

theorem edge_finrank (p : ℕ) [Fact p.Prime] : Module.finrank ℚ (Edge p) = 2*p-1 := by
  have h := Fintype.card_subtype_compl (fun j : ZMod p => j = 0)
  rw [ZMod.card, Fintype.card_subtype_eq] at h
  have hc : Fintype.card {j : ZMod p // j ≠ 0} = p-1 := h
  unfold Edge
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, ZMod.card, hc]
  have hp := (Fact.out : p.Prime).pos
  omega

theorem rational_inversion (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Module.finrank ℚ (physical p) = 5*p-1 := by
  rw [(rationalChart hp).finrank_eq]
  unfold Payload
  rw [Module.finrank_prod, Module.finrank_prod, edge_finrank, knob_finrank]
  omega

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

theorem rational_five : Module.finrank ℚ (physical 5) = 24 :=
  rational_inversion 5 (by decide)

end BHT10.Rational
