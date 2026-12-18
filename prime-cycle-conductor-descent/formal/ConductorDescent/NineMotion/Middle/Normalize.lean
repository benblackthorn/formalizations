module

public import ConductorDescent.NineMotion.Middle.Pairing
public import ConductorDescent.Applications.OddOrder
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Normalizing the skew profile

Put a greatest directed difference at lag one. If this difference
is two, no other unoriented lag can have size two. In the ternary
case choose the largest word among all dilations.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset OddCatalog

variable {m : ℤ} {v : Weights} {d : Site}

/-- Read v along the multiples of d modulo 29. -/
@[expose] def rotate (v : Weights) (d : Site) : Weights := fun i => v (d*i)

private theorem commute (hd : d ≠ 0) (a b : Weights) (i : Site) :
    test a b i = test (rotate a d⁻¹) (rotate b d⁻¹) (d*i) := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  apply Fintype.sum_equiv (Equiv.mulLeft₀ d hd)
  intro j
  simp only [rotate, Equiv.mulLeft₀_apply, mul_add, inv_mul_cancel_left₀ hd]

theorem rotated (h : Conditions m v) (hd : d ≠ 0) : Conditions m (rotate v d) := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  refine ⟨by rw [rotate, mul_zero, h.at_zero], (change hd v).symm ▸ h.total,
    fun i => h.lower _, ?_, ?_, ?_⟩
  · intro i
    simp only [rotate, mul_neg]
    exact h.skew _
  · intro i j hi hj
    simp only [rotate, mul_neg] at hi hj
    exact mul_left_cancel₀ hd (h.unique _ _ hi hj)
  · intro a b ha hb
    simp_rw [commute hd a b]
    exact (change hd (fun j => v j * test (rotate a d⁻¹) (rotate b d⁻¹) j)).symm ▸
      h.positive _ _ ((change (inv_ne_zero hd) a).trans ha) ((change (inv_ne_zero hd) b).trans hb)

/-- Two bits in increasing order for each of the values −1, 0, 1. -/
@[expose] def tag (v : Weights) (j : ℕ) : Bool :=
  let k := skewPart v (13 - j/2)
  if j%2 = 0 then decide (k = 0) else decide (0 < k)

/-- The integer ordering key formed from the 28 comparison bits. -/
@[expose] def order (v : Weights) : ℕ := rank (tag v) 28

/-- The chosen first lag has greatest skew. Among ties take greatest order. -/
structure Normal (v : Weights) : Prop where
  greatest : ∀ j, v j - v (-j) ≤ skewPart v 0
  largest : ∀ j : Site, j ≠ 0 → v j - v (-j) = skewPart v 0 → order (rotate v j) ≤ order v

theorem normalize (v : Weights) : ∃ d : Site, d ≠ 0 ∧ Normal (rotate v d) := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  let D : Finset Site := univ.erase 0
  have hm (x) : x ∈ D ↔ x ≠ 0 := by simp [D]
  let f (x : Site) := v x - v (-x)
  obtain ⟨a,ha,ha'⟩ := exists_max_image D f ⟨1,(hm 1).mpr (by decide)⟩
  let S := D.filter (fun i => f i = f a)
  obtain ⟨d,hd,hs⟩ := exists_max_image S (fun i => order (rotate v i))
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  have h0 := (hm d).mp hd
  have h1 : skewPart (rotate v d) 0 = f a := by
    simp only [skewPart, lag, rotate, zero_add, Nat.cast_one, mul_one, mul_neg]
    exact he
  refine ⟨d,h0,fun j => ?_,fun j hj hj' => ?_⟩
  · simp only [h1,rotate,mul_neg]
    by_cases hx : d*j = 0
    · have hl := ha' (-a) ((hm _).mpr (neg_ne_zero.mpr ((hm a).mp ha)))
      simp only [f,neg_neg] at hl ⊢
      rw [hx,neg_zero]
      omega
    exact ha' _ ((hm _).mpr hx)
  simp only [h1,rotate,mul_neg] at hj'
  have hv : rotate (rotate v d) j = rotate v (d*j) := by
    ext i
    simp only [rotate,mul_assoc]
  rw [hv]
  exact hs _ (mem_filter.mpr ⟨(hm _).mpr (mul_ne_zero h0 hj),hj'⟩)

end ConductorDescent.NineMotion.Middle
