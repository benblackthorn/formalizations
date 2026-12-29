module

public import RFT31P1827LagCertificate
public import RFT31P26CoefficientExpansion

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate

open P26Certificate (evalVector color height Coefficient colourVector addCoefficient letter)
open scoped BigOperators

/-- The two outer bins are actual signed powers; the three inner bins
use the same coordinate convention as the width-one certificate. -/
noncomputable abbrev evalFive (ξ t : ℂ) (a : FiveBins) : ℂ :=
  P26Certificate.evalLag ξ t a.central +
    evalVector ξ a.negTwo * t ^ (-2 : Int) + evalVector ξ a.posTwo * t ^ (2 : Int)

private theorem eval_insert (ξ t : ℂ) (d : Int) (v : Coefficient)
    (a : FiveBins) (h : (insert d v a).central.outside = 0) :
    evalFive ξ t (insert d v a) = evalFive ξ t a + evalVector ξ v * t ^ d := by
  have hd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
    by_cases hm2 : d = -2
    · exact Or.inl hm2
    by_cases hm : d = -1
    · exact Or.inr (Or.inl hm)
    by_cases hz : d = 0
    · exact Or.inr (Or.inr (Or.inl hz))
    by_cases hp : d = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    by_cases hp2 : d = 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr hp2)))
    simp [insert, P26Certificate.insert, hm2, hm, hz, hp, hp2] at h
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [insert, P26Certificate.insert, evalFive, P26Certificate.evalLag, evalVector,
      addCoefficient, Int.cast_add] <;> ring

private theorem outside_le_insert (d : Int) (v : Coefficient) (a : FiveBins) :
    a.central.outside ≤ (insert d v a).central.outside := by
  by_cases hm2 : d = -2
  · simp [insert, hm2]
  by_cases hp2 : d = 2
  · simp [insert, hp2]
  by_cases hm : d = -1
  · simp [insert, P26Certificate.insert, hm]
  by_cases hz : d = 0
  · simp [insert, P26Certificate.insert, hz]
  by_cases hp : d = 1
  · simp [insert, P26Certificate.insert, hp]
  · simp [insert, P26Certificate.insert, hm2, hp2, hm, hz, hp]

private abbrev step (d : Nat → Int) (v : Nat → Coefficient)
    (a : FiveBins) (n : Nat) := insert (d n) (v n) a

private theorem outside_le_fold (d : Nat → Int) (v : Nat → Coefficient)
    (xs : List Nat) (a : FiveBins) :
    a.central.outside ≤ (xs.foldl (step d v) a).central.outside := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons n xs ih =>
    exact (outside_le_insert (d n) (v n) a).trans (ih (step d v a n))

private theorem eval_fold (ξ t : ℂ) (d : Nat → Int) (v : Nat → Coefficient)
    (xs : List Nat) (a : FiveBins)
    (hz : (xs.foldl (step d v) a).central.outside = 0) :
    evalFive ξ t (xs.foldl (step d v) a) =
      evalFive ξ t a + (xs.map fun n => evalVector ξ (v n) * t ^ d n).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons n xs ih =>
    change (xs.foldl (step d v) (step d v a n)).central.outside = 0 at hz
    have hzero : (step d v a n).central.outside = 0 :=
      Nat.eq_zero_of_le_zero ((outside_le_fold d v xs (step d v a n)).trans_eq hz)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (step d v a n) hz, eval_insert ξ t (d n) (v n) a hzero]
    exact add_assoc _ _ _

/-- No assumption is made about omitted exponents beyond the fold's
explicit outside count, discharged below by the literal certificates. -/
theorem coefficientExpansion (p : Fin 29) (b : Bool) (h : Time)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : t ≠ 0)
    (hz : (coefficients p b h).central.outside = 0) :
    (∑ j, letter p b ξ t (j + h) / letter p b ξ t j) =
      evalFive ξ t (coefficients p b h) := by
  let d (n : Nat) : Int := height p b ((n : Time) + h) - height p b (n : Time)
  let v (n : Nat) : Coefficient :=
    colourVector ((color p b ((n : Time) + h) + 2 * color p b (n : Time)) % 3)
  let a : FiveBins := ⟨⟨(0, 0), (0, 0), (0, 0), 0⟩, (0, 0), (0, 0)⟩
  have he : coefficients p b h = (List.range 26).foldl (step d v) a := by
    unfold coefficients
    apply congrArg (fun next : FiveBins → Nat → FiveBins => (List.range 26).foldl next a)
    rfl
  rw [he] at hz ⊢
  rw [eval_fold ξ t d v (List.range 26) a hz,
    show evalFive ξ t a = 0 by simp [a, evalFive, P26Certificate.evalLag, evalVector], zero_add]
  rw [← P26Certificate.range_sum (fun j => letter p b ξ t (j + h) / letter p b ξ t j)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro n _
  dsimp [letter, d, v]
  rw [mul_div_mul_comm, P26Certificate.colour_ratio hξ, ← zpow_sub₀ ht]

/-- Common colour factor one plus twice the cube root. -/
noncomputable abbrev colourFactor (ξ : ℂ) := 1 + 2 * ξ

/-- Laurent expression for a lag with first and second antisymmetric harmonics. -/
noncomputable abbrev lagPolynomial (ξ t : ℂ) (a₁ a₂ : Nat → Int) (h : Time) : ℂ :=
  (if h = 0 then 26 else -1) +
    colourFactor ξ * ((a₁ h.val : ℂ) * (t - t⁻¹) +
      (a₂ h.val : ℂ) * (t^2 - (t^2)⁻¹))

private theorem eval_reference (ξ t : ℂ) (a₁ a₂ : Nat → Int) (h : Time) :
    evalFive ξ t (reference a₁ a₂ h.val) = lagPolynomial ξ t a₁ a₂ h := by
  by_cases H : h = 0
  · subst h
    norm_num [evalFive, P26Certificate.evalLag, evalVector, reference, pair, lagPolynomial,
      colourFactor, Int.cast_mul, zpow_neg, zpow_natCast]; ring
  · have H' : h.val ≠ 0 := fun e => H ((ZMod.val_eq_zero h).1 e)
    norm_num [evalFive, P26Certificate.evalLag, evalVector, reference, pair, lagPolynomial,
      colourFactor, H, H', Int.cast_mul, zpow_neg, zpow_natCast]; ring

theorem literalLag18 (b : Bool) (h : Time)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : t ≠ 0) :
    (∑ j, letter 17 b ξ t (j + h) / letter 17 b ξ t j) =
      lagPolynomial ξ t (a18 b) (a18 b) h := by
  rw [coefficientExpansion 17 b h hξ ht (outside_zero b h).1,
    coefficients18, eval_reference]

theorem literalLag27 (b : Bool) (h : Time)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : t ≠ 0) :
    (∑ j, letter 26 b ξ t (j + h) / letter 26 b ξ t j) =
      lagPolynomial ξ t (a27one b) (a27two b) h := by
  rw [coefficientExpansion 26 b h hξ ht (outside_zero b h).2,
    coefficients27, eval_reference]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate
