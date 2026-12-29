module

public import BHT10RationalBucket
public import BHT10ProfileSplit
public import BHP3OrderedCells
public import Mathlib.Data.Fintype.Prod
import BHC5RowIncidence
import BHC5LiteralClock

public section

/-! The signed H₅ representative after a single global phase is dropped:
(V₁, -V₃; -V₂, -V₄), Vᵤ[a,b]=ξ^(u*(b-a)^2).
Both axes retain original outer-bit / inner-key order. -/
noncomputable section
open BHP3Rect Butson.FourierLetter Butson.SheetMeasure
open scoped ComplexConjugate
namespace BHT10.OrderTen.FiveCycle
local notation "Key" => (ZMod 5)
/-- An outer bit and a residue modulo five indexing an order-ten site. -/
abbrev Site := Bool × Key

/-- Quadratic coefficients `1,3` in the upper blocks and `2,4` in the lower blocks. -/
@[expose] def chirp : Bool → Bool → Key
  | false, false => 1
  | false, true  => 3
  | true,  false => 2
  | true,  true  => 4

/-- Keep the upper-left block positive and negate the other three blocks. -/
@[expose] def paint : Bool → Bool → ℂ → ℂ
  | false, false, z => z
  | false, true,  z => -z
  | true,  false, z => -z
  | true,  true,  z => -z

/-- Order-ten matrix built from four signed quadratic chirps of a fifth root. -/
@[expose] def signedH (ξ : ℂ) : Matrix Site Site ℂ :=
  Matrix.of fun i j => paint i.1 j.1 (tone ξ (chirp i.1 j.1 * (j.2-i.2)^2))

/-- Rational velocity arrays satisfying the signed chirp's linearized row equations. -/
@[expose] def rationalRow (ξ : ℂ) (X : Velocity) : Prop :=
  Matrix.of X ∈ Numbered.rows (Rat.castHom ℂ) (signedH ξ)

/-- Difference of the two quadratic phases within a single block, as an exponent. -/
@[expose] def rate (u a c b : Key) : Key := u*((b-a)^2-(b-c)^2)

/-- Difference of two velocity rows in one block at column key `b`. -/
@[expose] def delta (X : Velocity) (s t : Bool) (a c b : Key) : ℚ :=
  X (s,a) (t,b) - X (s,c) (t,b)

/-- Combined coefficient at an exponent from both column blocks for two rows in one block. -/
@[expose] def sameCoeff (X : Velocity) (s : Bool) (a c k : Key) : ℚ :=
  bucket (rate (chirp s false) a c) (delta X s false a c) k +
    bucket (rate (chirp s true) a c) (delta X s true a c) k

variable {ξ : ℂ} {X : Velocity}

/-- Contribution of one column to the linearized row equation of the signed chirp. -/
private def summand (ξ : ℂ) (X : Velocity) (s w : Bool) (a c : Key) (t : Bool) (b : Key) :=
  signedH ξ (s,a) (t,b) * conj (signedH ξ (w,c) (t,b)) *
    (algebraMap ℚ ℂ) (X (s,a) (t,b) - X (w,c) (t,b))

private theorem panels (hx : rationalRow ξ X) (s w : Bool) (a c : Key) :
    (∑ b : Key, summand ξ X s w a c false b) +
    (∑ b : Key, summand ξ X s w a c true b) = 0 := by
  have h := (Cyclo.all_rows (Rat.castHom ℂ) (signedH ξ) (Matrix.of X)).mp hx (s,a) (w,c)
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset Bool) = {false,true} by decide,
    Finset.sum_insert (show false ∉ ({true} : Finset Bool) by decide), Finset.sum_singleton] at h
  simpa only [summand, Matrix.of_apply, map_sub] using! h

private theorem same_term (hz : IsPrimitiveRoot ξ 5) (X : Velocity)
    (s t : Bool) (a c b : Key) :
    summand ξ X s s a c t b =
      tone ξ (rate (chirp s t) a c b) * (algebraMap ℚ ℂ) (delta X s t a c b) := by
  simp only [rate, mul_sub]
  cases s <;> cases t <;>
    simp only [summand, signedH, Matrix.of_apply, paint, map_neg, Partial.tone_neg hz, neg_mul,
      mul_neg, neg_neg, ← tone_add hz, sub_eq_add_neg, delta]

theorem same_constant (hz : IsPrimitiveRoot ξ 5) (hx : rationalRow ξ X)
    (s : Bool) (a c i j : Key) : sameCoeff X s a c i = sameCoeff X s a c j := by
  refine equal_buckets hz (sameCoeff X s a c) ?_ i j
  simp only [sameCoeff, map_add, mul_add, Finset.sum_add_distrib, collect_bucket]
  simpa only [same_term hz] using panels hx s s a c

private theorem mixed_left (hz : IsPrimitiveRoot ξ 5) (X : Velocity) (a c b : Key) :
    summand ξ X false true a c false b =
      -(tone ξ ((b-a)^2-2*(b-c)^2) * (algebraMap ℚ ℂ) (rowDelta X a c false b)) := by
  simp only [summand, signedH, Matrix.of_apply, paint, chirp, one_mul, map_neg, Partial.tone_neg hz,
    mul_neg, neg_mul, ← tone_add hz, sub_eq_add_neg, rowDelta]

private theorem mixed_right (hz : IsPrimitiveRoot ξ 5) (X : Velocity) (a c b : Key) :
    summand ξ X false true a c true b =
      tone ξ (3*(b-a)^2-4*(b-c)^2) * (algebraMap ℚ ℂ) (rowDelta X a c true b) := by
  simp only [summand, signedH, Matrix.of_apply, paint, chirp, map_neg, Partial.tone_neg hz,
    mul_neg, neg_mul, neg_neg, ← tone_add hz, sub_eq_add_neg, rowDelta]

theorem mixed_constant (hz : IsPrimitiveRoot ξ 5) (hx : rationalRow ξ X)
    (a c i j : Key) : signedCoeff X a c i = signedCoeff X a c j := by
  refine equal_buckets hz (signedCoeff X a c) ?_ i j
  change (∑ k : Key, tone ξ k * (algebraMap ℚ ℂ)
    (bucket (fun b => 3*(b-a)^2-4*(b-c)^2) (rowDelta X a c true) k -
     bucket (fun b => (b-a)^2-2*(b-c)^2) (rowDelta X a c false) k)) = 0
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, collect_bucket]
  have h := panels hx false true a c
  simp only [mixed_left hz, mixed_right hz, Finset.sum_neg_distrib] at h
  rw [sub_eq_add_neg, add_comm]
  exact h

end BHT10.OrderTen.FiveCycle
end
