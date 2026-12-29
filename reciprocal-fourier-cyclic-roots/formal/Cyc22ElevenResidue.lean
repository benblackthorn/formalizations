module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section

/- Eleven signed bins, with exponent 10 isolated.  A decoder is tested
   once per prime.  The test does not need a primitive-root oracle. -/
namespace Cyc22.Eleven

/-- Ten indices for evaluation away from the trivial eleventh root. -/
abbrev D := Fin 10

/-- Ten lower integer coefficients and the coefficient of degree ten. -/
structure Bins where
  /-- Coefficients at the first ten powers of the evaluation point. -/
  low : D → ℤ
  /-- Coefficient of the tenth power in the eleven-term sum. -/
  top : ℤ

/-- Lower coefficient minus the common top coefficient. -/
@[expose]
def Bins.diff (c : Bins) (i : D) : ℤ := c.low i - c.top

/-- Absolute bound of eleven factorial on each reduced coefficient. -/
@[expose]
def Bins.Small (c : Bins) : Prop :=
  ∀ i, -39916800 ≤ c.diff i ∧ c.diff i ≤ 39916800

section Ring
variable {K : Type*} [CommRing K]

/-- Geometric sum of the eleven powers starting at degree zero. -/
@[expose]
def geom (z : K) : K := (∑ i : D, z ^ i.val) + z ^ 10

/-- Evaluation of the eleven integer coefficients at a chosen ring element. -/
@[expose]
def Bins.value (c : Bins) (z : K) : K :=
  (∑ i : D, z ^ i.val * (c.low i : K)) + z ^ 10 * (c.top : K)

/-- Linear independence of the first ten powers for integer coefficients. -/
@[expose]
def Independent (z : K) : Prop :=
  ∀ v : D → ℤ, (∑ i : D, z ^ i.val * (v i : K)) = 0 → ∀ i, v i = 0

theorem value_reduced (c : Bins) {z : K} (hz : geom z = 0) :
    c.value z = ∑ i : D, z ^ i.val * (c.diff i : K) := by
  unfold geom at hz
  have h : (∑ i : D, z ^ i.val) = -(z ^ 10) := by
    calc
      _ = (∑ i : D, z ^ i.val) + z ^ 10 - z ^ 10 := by ring
      _ = _ := by rw [hz, zero_sub]
  simp only [Bins.value, Bins.diff, Int.cast_sub, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h, neg_mul, sub_neg_eq_add]

theorem zero_of_flat (c : Bins) {z : K} (hz : geom z = 0)
    (flat : ∀ i, c.diff i = 0) : c.value z = 0 := by
  rw [value_reduced c hz]
  apply Finset.sum_eq_zero
  intro i _
  rw [flat i, Int.cast_zero, mul_zero]

theorem flat_of_zero (c : Bins) {z : K} (hz : geom z = 0)
    (hi : Independent z) (hv : c.value z = 0) : ∀ i, c.diff i = 0 :=
  hi c.diff ((value_reduced c hz).symm.trans hv)

end Ring

section Split
variable {p : ℕ}

/-- First ten positive powers of a chosen prime-field element. -/
@[expose]
def points (a : ZMod p) (k : D) : ZMod p := a ^ (k.val + 1)

/-- Matrix evaluating powers zero through nine at the specified points. -/
@[expose]
def evaluation (x : D → ZMod p) : Matrix D D (ZMod p) :=
  Matrix.of fun k i => (x k) ^ i.val

/-- Candidate inverse evaluation matrix using the complementary powers and a scale. -/
@[expose]
def decoder (x : D → ZMod p) (u : ZMod p) : Matrix D D (ZMod p) :=
  Matrix.of fun i k => u * ((x k) ^ (11 - i.val) - x k)

/-- Boolean check of the geometric sum at one evaluation point. -/
@[expose]
def rootCell (x : D → ZMod p) (k : D) : Bool := decide (geom (x k) = 0)

/-- Boolean check of one entry of the decoder times the evaluation matrix. -/
@[expose]
def backCell (x : D → ZMod p) (u : ZMod p) (i j : D) : Bool :=
  decide ((decoder x u * evaluation x) i j = (1 : Matrix D D (ZMod p)) i j)

/-- Geometric sum and left inverse checks at all evaluation indices. -/
structure Good (x : D → ZMod p) (u : ZMod p) : Prop where
  roots : ∀ k, rootCell x k = true
  left : ∀ i j, backCell x u i j = true

theorem Good.root {x : D → ZMod p} {u : ZMod p} (h : Good x u) (k : D) :
    geom (x k) = 0 := of_decide_eq_true (h.roots k)

theorem Good.decode {x : D → ZMod p} {u : ZMod p} (h : Good x u)
    (c : Bins) (hv : ∀ k, c.value (x k) = 0) (i : D) :
    (c.diff i : ZMod p) = 0 := by
  let v : D → ZMod p := fun j => c.diff j
  have he : (evaluation x).mulVec v = 0 := by
    funext k
    rw [Matrix.mulVec_apply_eq_sum]
    change (∑ j : D, (x k) ^ j.val * (c.diff j : ZMod p)) = 0
    exact (value_reduced c (h.root k)).symm.trans (hv k)
  have hb : decoder x u * evaluation x = 1 :=
    Matrix.ext fun a b => of_decide_eq_true (h.left a b)
  have hz := congrArg (fun w => (decoder x u).mulVec w) he
  change (decoder x u).mulVec ((evaluation x).mulVec v) =
    (decoder x u).mulVec 0 at hz
  rw [Matrix.mulVec_mulVec, hb, Matrix.one_mulVec, Matrix.mulVec_zero] at hz
  exact congrFun hz i

end Split

/- 828*90971 - 827*91081 = 1. The factors are combined before
   using the signed bound; no one-prime inference is made. -/
theorem small_crt (x : ℤ) (lo : -39916800 ≤ x) (hi : x ≤ 39916800)
    (hp : (x : ZMod 90971) = 0) (hq : (x : ZMod 91081) = 0) : x = 0 := by
  obtain ⟨a, ha⟩ : (90971 : ℤ) ∣ x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 90971).mp hp
  obtain ⟨b, hb⟩ : (91081 : ℤ) ∣ x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 91081).mp hq
  have hpq : x = 8285729651 * (828*b - 827*a) := by
    calc
      x = 828 * 90971 * x - 827 * 91081 * x := by ring
      _ = 828 * 90971 * (91081*b) - 827 * 91081 * (90971*a) := by
        rw [← hb, ← ha]
      _ = _ := by ring
  rcases lt_trichotomy (828*b - 827*a) 0 with h | h | h
  · omega
  · rw [hpq, h, mul_zero]
  · omega

theorem flat_of_places {x : D → ZMod 90971} {y : D → ZMod 91081}
    {u : ZMod 90971} {v : ZMod 91081} (hx : Good x u) (hy : Good y v)
    (c : Bins) (hc : c.Small)
    (hp : ∀ k, c.value (x k) = 0) (hq : ∀ k, c.value (y k) = 0) :
    ∀ i, c.diff i = 0 :=
  fun i => small_crt _ (hc i).1 (hc i).2 (hx.decode c hp i) (hy.decode c hq i)

end Cyc22.Eleven
