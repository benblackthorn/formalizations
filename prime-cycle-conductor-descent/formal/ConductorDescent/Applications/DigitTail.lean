module

public import ConductorDescent.Applications.DigitQuadratic
public import ConductorDescent.Applications.DigitLeading
import Mathlib.Algebra.Field.ZMod

/-!
# A projective parameter in the tail

When the initial products are all pivot columns, any nonzero
point has a nonzero coordinate outside their block. Scaling
the last nonzero coordinate to one gives a finite set of
choices for the tail.
-/

public section

namespace ConductorDescent.DigitCheck

/-- The first k coordinates have no free quadratic product. -/
@[expose]
def locked (w d k : ℕ) (Q : ℕ → Lanes) : ℕ :=
  tally w (pivot w (triangle d) 32 Q) (triangle k) 0

/-- The tail of the parameter word has last nonzero entry one. -/
@[expose]
def NormalTail (k d : ℕ) (y : Word) : Prop :=
  ∃ j, k ≤ j ∧ j < d ∧ y j = 1 ∧ ∀ i < d, j < i → y i = 0

variable {w p d k : ℕ} {Q : ℕ → Lanes} {y z : Word}

theorem Products.nonzero (h : Products d z y) (hx : ∃ i < d, y i ≠ 0) :
    ∃ i < triangle d, z i ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨i, hi, he⟩ := hx
  exact ⟨_, tri_lt hi le_rfl, by rw [h i hi i le_rfl]; exact mul_ne_zero he he⟩

private theorem tail_nonzero (h : Products d z y) (hs : Satisfies w p (triangle d) 32 Q z)
    (hp : p < w) (hl : (locked w d k Q).testBit p = true) (hx : ∃ i < d, y i ≠ 0) :
    ∃ i < d, k ≤ i ∧ y i ≠ 0 := by
  obtain ⟨r, hr, hk, hz⟩ := hs.leading hp hl (h.nonzero hx)
  obtain ⟨i, hi, j, hj, rfl⟩ := product_index hr
  have he : k ≤ i := le_of_not_gt fun hlt => hk.not_gt (tri_lt hlt hj)
  refine ⟨i, hi, he, fun hn => hz ?_⟩
  rw [h i hi j hj, hn, zero_mul]

theorem Point.normalize (h : Point w p d Q) (hp : p < w) (hl : (locked w d k Q).testBit p = true) :
    ∃ y z, Products d z y ∧ Satisfies w p (triangle d) 32 Q z ∧ NormalTail k d y := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨y, z, hz, hs, hx⟩ := h
  obtain ⟨a, ha, hk, hn⟩ := tail_nonzero hz hs hp hl hx
  obtain ⟨j, hj, hy, he⟩ := last_nonzero hx
  have hkj : k ≤ j := le_trans hk (le_of_not_gt fun hl => hn (he a ha hl))
  exact ⟨_, _, hz.scale (y j)⁻¹, hs.scale _, j, hkj, hj, inv_mul_cancel₀ hy, fun i hi hji => by
    dsimp only
    rw [he i hi hji, mul_zero]⟩

end ConductorDescent.DigitCheck
