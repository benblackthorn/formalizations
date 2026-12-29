module

public import RFT31A32Lag

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Rotate the four trace slots, not the odd wave. -/
theorem Traces.turn32 {d e r f : ℂ} (h : Traces d e r f) : Traces r f e d := by
  constructor
  · linear_combination h.rf
  · linear_combination h.de
  · linear_combination h.dr
  · linear_combination h.ef
  · linear_combination h.er
  · linear_combination h.df
  · exact h.rr
  · exact h.ff
  · exact h.ee
  · exact h.dd
  · linear_combination h.all

theorem read_heights32 {p w : ℂ} (hp : IsPrimitiveRoot p 12)
    (hx : (w^2)^13 = 1) :
    let u := p^4
    let v := p^8
    let d := qBlock (w^2)
    let e := fBlock (w^2)
    let r := eBlock (w^2)
    let f := dBlock (w^2)
    low32 p w = g₀ u v d e f + w*g₁ u v d e f ∧
    high32 p w = hh u r + w*hh v r ∧
    star (low32 p w) = g₀ v u e d r + star w*g₁ v u e d r ∧
    star (high32 p w) = hh v f + star w*hh u f := by
  obtain ⟨hd,he,hr,hf⟩ := star_traces hx
  have hu := star_pair (i:=4) (j:=8) hp.pow_eq_one (by decide) rfl
  have hv := star_pair (i:=8) (j:=4) hp.pow_eq_one (by decide) rfl
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [low32, high32, g₀, g₁, hh, star_add, star_mul, star_neg,
      star_one, hu, hv, hd, he, hr, hf] <;> ring

/-- Diagonal term of the family 32 product. -/
@[expose] def diagonal32 (w : ℂ) : ℂ :=
  (qBlock (w^2) + fBlock (w^2) - 1) * (w - star w)

/-- Mixed frequency term in the family 32 product. -/
@[expose] def mixed32 (w : ℂ) : ℂ :=
  (qBlock (w^2) + fBlock (w^2) - (eBlock (w^2) + dBlock (w^2))) -
    (eBlock (w^2) - dBlock (w^2)) * (w + star w)

theorem products32 {p w : ℂ} (hp : IsPrimitiveRoot p 12)
    (hx : (w^2)^13 = 1) (hne : w^2 ≠ 1) :
    constantPart32 p w = 27 + skew31 p * diagonal32 w ∧
    crossPart32 p w = p^4 * skew31 p * mixed32 w := by
  have h := (traces_at hx hne).turn32
  have hw : w * star w = 1 := by
    have ht : w^26 = 1 := (pow_mul w 2 13).trans hx
    have hs : star w = w^25 := by
      simpa only [pow_one] using star_pair (i:=1) (j:=25) ht (by decide) rfl
    rw [hs, ← pow_succ']
    exact ht
  obtain ⟨a,b,c,d⟩ := read_heights32 hp hx
  constructor
  · unfold constantPart32 skew31 diagonal32
    rw [c,d,a,b]
    linear_combination read_constant (colour_pair hp) h hw
  · unfold crossPart32 skew31 mixed32
    rw [c,b]
    exact read_cross (colour_pair hp) h hw

end RFT31.OriginalSix.Pilot
