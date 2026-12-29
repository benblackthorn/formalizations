module

public import Cyc22EraseSplitHoleTests

public section

/- Eliminate the complex amplitudes before applying the folded
   integer moment test. Neither row nor column is divided. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

variable {q : ℂ} {k : ℕ}

/-- Power sum of a linear combination over all ordered pairs from the half. -/
@[expose] def prodMass (P : Finset F) (k : ℕ) (r s : F) :=
  ∑ i ∈ P, ∑ j ∈ P, (r*i+s*j)^k

/-- Double difference of the two-variable power sums in both coefficients. -/
@[expose] def corner (P : Finset F) (k : ℕ) (r u s v : F) :=
  (prodMass P k r s - prodMass P k r v) -
  (prodMass P k u s - prodMass P k u v)

/-- Antisymmetrization of the double power difference in the two centers. -/
@[expose] def detMass (P : Finset F) (k : ℕ) (a b c y z : F) :=
  corner P k (a-y) (c-y) (b-z) (c-z) -
  corner P k (a-z) (c-z) (b-y) (c-y)

/-- Vanishing of determinant moments in degrees one through nine at all center pairs. -/
@[expose] def Blank (P Y : Finset F) (a b c : F) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 9 → ∀ y ∈ Y, ∀ z ∈ Y, detMass P k a b c y z = 0

theorem gather (P : Finset F) (f : F → ℂ) (g : F → F) (h : ∀ j, Code q k (f j) (g j)) :
    Code q k (∑ j ∈ P, f j) (∑ j ∈ P, g j) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert j P hj ih =>
    obtain ⟨u,a,b⟩ := h j
    obtain ⟨v,c,d⟩ := ih
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    refine ⟨fun i => u i + v i,?_,?_⟩
    · simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,a,c]
    · simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,b,d]

theorem coded_product (hq : IsPrimitiveRoot q 22) (P : Finset F) (r s : F) :
    Code q k (tones q P r * tones q P s) (prodMass P k r s) := by
  unfold tones prodMass
  rw [Finset.sum_mul]
  refine gather P _ _ ?_
  intro i
  rw [Finset.mul_sum]
  refine gather P _ _ ?_
  intro j
  have e := code_finite (q := q) (k := k) (fun _ : Unit => (1:ℤ))
    (fun _ => r*i+s*j)
  simpa [chi_add hq] using e

theorem coded_corner (hq : IsPrimitiveRoot q 22) (P : Finset F) (r u s v : F) :
    Code q k ((tones q P r-tones q P u)*(tones q P s-tones q P v))
      (corner P k r u s v) := by
  rw [sub_mul,mul_sub,mul_sub]
  exact ((coded_product hq P r s).sub (coded_product hq P r v)).sub
    ((coded_product hq P u s).sub (coded_product hq P u v))

theorem blank_rows (hq : IsPrimitiveRoot q 22) (P Y : Finset F) (a b c : F)
    (X U Z : ℂ) (nx : X ≠ 0) (sum : X+U+Z=0)
    (row : ∀ y ∈ Y, X*tones q P (a-y)+U*tones q P (b-y)+Z*tones q P (c-y)=0) :
    Blank P Y a b c := by
  let f (r y : F) := tones q P (r-y) - tones q P (c-y)
  have dep (y : F) (hy : y ∈ Y) : X*f a y = -(U*f b y) := by
    have zero : X*f a y + U*f b y = 0 := by
      calc
        _ = (X*tones q P (a-y)+U*tones q P (b-y)+Z*tones q P (c-y)) -
            (X+U+Z)*tones q P (c-y) := by unfold f; ring
        _ = _ := by rw [row y hy,sum,zero_mul,sub_zero]
    calc
      _ = (X*f a y + U*f b y) - U*f b y := by ring
      _ = _ := by rw [zero,zero_sub]
  have eqn (y : F) (hy : y ∈ Y) (z : F) (hz : z ∈ Y) :
      f a y * f b z = f a z * f b y := by
    apply mul_left_cancel₀ nx
    rw [← mul_assoc,← mul_assoc,dep y hy,dep z hz]
    ring
  intro i lo hi y hy z hz
  unfold detMass
  apply sub_eq_zero.mpr
  exact code_nine (coded_corner (k := i) hq P (a-y) (c-y) (b-z) (c-z))
    (coded_corner hq P (a-z) (c-z) (b-y) (c-y)) hq lo hi (eqn y hy z hz)

theorem single_tone (k : ℕ) (a b c y z : F) :
    detMass {1} k a b c y z = 0 := by
  have swap (r s : F) : (r-y)+(s-z) = (r-z)+(s-y) := by ring
  have entry (r s : F) : prodMass {1} k r s = (r+s)^k := by simp [prodMass]
  unfold detMass corner
  simp only [entry,swap,sub_self]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
