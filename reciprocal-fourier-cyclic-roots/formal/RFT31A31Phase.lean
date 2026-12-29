module

public import RFT31A31Orbit

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Two reciprocal colours satisfying the cube-root sum and square relations. -/
structure ColourPair (u v : ℂ) : Prop where
  uv : u*v = 1
  uv_sum : u+v = -1
  uu : u^2 = v
  vv : v^2 = u

theorem ColourPair.flip {u v : ℂ} (c : ColourPair u v) :
    ColourPair v u :=
  ⟨(mul_comm _ _).trans c.uv, (add_comm _ _).trans c.uv_sum, c.vv, c.uu⟩

theorem ColourPair.difference {u v : ℂ} (c : ColourPair u v) :
    u * (v-u) = 1-v := by
  linear_combination c.uv - c.uu

theorem ColourPair.square {u v : ℂ} (c : ColourPair u v) :
    (v-u)^2 = -3 := by
  linear_combination c.uu + c.vv - 2 * c.uv + c.uv_sum

theorem colour_pair {q : ℂ} (hq : IsPrimitiveRoot q 12) :
    ColourPair (q^4) (q^8) := by
  have h := hq.pow_eq_one
  have hn : q^4 ≠ 1 := by
    intro he
    have := Nat.le_of_dvd (by decide : 0 < 4) (hq.dvd_of_pow_eq_one 4 he)
    omega
  constructor
  · rw [← pow_add]; exact h
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination h
  · exact (pow_mul q 4 2).symm
  · linear_combination q^4 * h

/-- Difference of the eighth and fourth powers in family 31. -/
@[expose] def skew31 (q : ℂ) : ℂ := q^8 - q^4

theorem star_skew31 {q : ℂ} (hq : IsPrimitiveRoot q 12) :
    star (skew31 q) = -skew31 q := by
  unfold skew31
  rw [star_sub, star_pair (i:=8) (j:=4) hq.pow_eq_one (by decide) rfl,
    star_pair (i:=4) (j:=8) hq.pow_eq_one (by decide) rfl]
  ring

/-- First linear combination of the three blocks with colour factors. -/
@[expose] def g₀ (u v d e f : ℂ) : ℂ := -v*d-u*e-f
/-- Second linear combination of the three blocks with colour factors. -/
@[expose] def g₁ (u v d e f : ℂ) : ℂ := v*d+e+u*f
/-- Constant one plus the colour times the chosen block. -/
@[expose] def hh (u r : ℂ) : ℂ := 1+u*r

/-- The coefficients of the two heights and their conjugates. -/
theorem read_heights {q w : ℂ} (hq : IsPrimitiveRoot q 12)
    (hx : (w^2)^13 = 1) :
    let u := q^4
    let v := q^8
    let d := dBlock (w^2)
    let e := eBlock (w^2)
    let r := qBlock (w^2)
    let f := fBlock (w^2)
    low q w = g₀ u v d e f + w*g₁ u v d e f ∧
    high q w = hh u r + w*hh v r ∧
    star (low q w) = g₀ v u e d r + star w*g₁ v u e d r ∧
    star (high q w) = hh v f + star w*hh u f := by
  obtain ⟨hd,he,hr,hf⟩ := star_traces hx
  have hu := star_pair (i:=4) (j:=8) hq.pow_eq_one (by decide) rfl
  have hv := star_pair (i:=8) (j:=4) hq.pow_eq_one (by decide) rfl
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [low, high, g₀, g₁, hh, star_add, star_mul, star_neg,
      star_one, hu, hv, hd, he, hr, hf] <;> ring

end RFT31.OriginalSix.Pilot
