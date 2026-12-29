module

public import BHP7Attach
public import BHP3OrderedDefects

import BHT1GaugeCut
import BHP7Edges
import Mathlib.Data.Fintype.Prod

public section

/- Separate exact sector counts from the physical marked rank.
The tensor attachment and the common unit intersection are supplied by
the actual seed proofs; diagonal and opposite edge orders count the
full rank before removing the single common stripe gauge. -/

noncomputable section
open BHP3Rect Butson.LinearDephase
namespace Butson.EightGap

variable {I J : Type} [Fintype I] [Fintype J]

/-- Dimensions of the two signed modes for the original operator and its twists. -/
structure Sectors (H : Matrix I I ℂ) : Prop where
  /-- The original operator has a 15-dimensional angular space. -/
  singlePlus : Module.finrank ℂ (mode (single H) 1) = 15
  /-- The original operator has a five-dimensional radial space. -/
  singleMinus : Module.finrank ℂ (mode (single H) (-1)) = 5
  /-- The common angular space of the twists has dimension twelve. -/
  jointPlus : Module.finrank ℂ (mode (family H) 1) = 12
  /-- The common radial space of the twists has dimension two. -/
  jointMinus : Module.finrank ℂ (mode (family H) (-1)) = 2

/-- Product order, least level and dephased defects for every anchor in the product. -/
@[expose] def Readout (K : Matrix J J ℝ) (H : Matrix I I ℂ) : Prop :=
  let m := Fintype.card J
  let N := Fintype.card (J × I)
  IsLeast (Level.attainable (ordered K H)) 8 ∧ N = 6 * m ∧
    ∀ a : J × I,
      let d := Numbered.defects (ordered K H) a
      d.1 = 10 * m^2 - 7 * m + 1 ∧
      d.2 = 7 * m^2 - 7 * m + 1 ∧
      12 * (d.1 - d.2) = N^2 ∧ d.1 - d.2 = 3 * m^2

variable [DecidableEq I] [Nonempty I] [LinearOrder J] [Nonempty J]
  {K : Matrix J J ℝ} {H : Matrix I I ℂ}

private theorem dimensions (k : RealHadamard K) (s : Core H) (p : Sectors H) :
    Module.finrank ℝ (Numbered.rows Complex.ofRealHom (ordered K H)) =
      10 * (Fintype.card J)^2 + 5 * Fintype.card J ∧
    Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (ordered K H)) =
      7 * (Fintype.card J)^2 + 5 * Fintype.card J := by
  have r := attach_real k s
  have q := attach_rat k s
  rw [joint_rank (single H) J, p.singlePlus, p.singleMinus] at r
  rw [joint_rank (family H) J, p.jointPlus, p.jointMinus] at q
  have count := ordered_count J
  constructor <;> omega

private theorem arithmetic (m E Q : ℕ) (hm : 0 < m)
    (hE : E = 10 * m^2 + 5 * m - (2 * (6 * m) - 1))
    (hQ : Q = 7 * m^2 + 5 * m - (2 * (6 * m) - 1)) :
    E = 10 * m^2 - 7 * m + 1 ∧ Q = 7 * m^2 - 7 * m + 1 ∧
      12 * (E - Q) = (6 * m)^2 ∧ E - Q = 3 * m^2 := by
  have hsq : m ≤ m^2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left m (show 1 ≤ m from hm)
  have e : E = 10 * m^2 - 7 * m + 1 := by omega
  have q : Q = 7 * m^2 - 7 * m + 1 := by omega
  have sq : (6 * m)^2 = 36 * m^2 := by ring
  refine ⟨e, q, ?_, ?_⟩
  · rw [sq]
    omega
  · omega

theorem ordered_readout (k : RealHadamard K) (h6 : Fintype.card I = 6)
    (s : Core H) (p : Sectors H) : Readout K H := by
  have hcard : Fintype.card (J × I) = 6 * Fintype.card J := by
    rw [Fintype.card_prod, h6, Nat.mul_comm]
  have full := dimensions k s p
  have bal := ordered_balanced k s.balanced
  unfold Readout
  dsimp only
  refine ⟨s.ordered_least k, hcard, ?_⟩
  intro a
  have er := (tangent_finrank a _
    (Butson.TensorScale.Literal.GaugeCut.gauge_in bal Complex.ofRealHom)).2
  have eq := (tangent_finrank a _
    (Butson.TensorScale.Literal.GaugeCut.gauge_in bal (Rat.castHom ℂ))).2
  rw [full.1, hcard] at er
  rw [full.2, hcard] at eq
  rw [hcard]
  exact arithmetic (Fintype.card J) _ _ Fintype.card_pos er eq

end Butson.EightGap
end
