module

public import RFT31A32Trace

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

theorem colour_root32 {q : ℂ} (hq : IsPrimitiveRoot q 12) :
    IsPrimitiveRoot (q^5) 12 := hq.pow_of_coprime 5 (by decide)

theorem zero_lag32 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) (l : Bool) :
    lagAt p32A q ω z (frequency (0,l)) = if l then 27 else 1 := by
  let w := node (ω^2) 0 l
  have hs : w^2 = 1 := by cases l <;> simp [w,node]
  have lo : low32 (q^5) w = low (q^5) w := by
    simp only [low32, low, hs, dBlock, eBlock, fBlock, qBlock, one_pow]
  have hi : high32 (q^5) w = high (q^5) w := by
    simp only [high32, high, hs, eBlock, qBlock, one_pow]
  have eq : constantPart32 (q^5) w = constantPart (q^5) w := by
    rw [constantPart32,lo,hi,constantPart]
  have ec : crossPart32 (q^5) w = crossPart (q^5) w := by
    rw [crossPart32,lo,hi,crossPart]
  have h := lag_A32 hq hω hz 0 l
  dsimp only at h
  rw [h,eq,ec]
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := endpoints31 (colour_root32 hq)
  cases l <;> simp [w,node,a,b,c,d]

/-- Diagonal and signed mixed contributions for family 32. -/
@[expose] def active32 (v w : ℂ) : ℂ :=
  diagonal32 w + (v*mixed32 w - v⁻¹*star (mixed32 w))

theorem lag_eta32 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) {b : Slot} (hb : b ≠ 0)
    {i : Slot} (hi : i ≠ 0) (l : Bool) :
    lagAt p32A q ω z (turn31 hω hb (i,l)) =
    27 + skew31 (q^5) * active32 ((q^5)^3*z) (node (eta31 ω b) i l) := by
  have ht : node (ω^2) (slotAt b i.val) l = node (eta31 ω b) i l := by
    simp only [node, raised_slot hω]
  have hp := colour_root32 hq
  obtain ⟨hx,hn⟩ := away_square (primitive_eta hω hb) hi l
  obtain ⟨hl,hc⟩ := products32 hp hx hn
  have h := lag_A32 hq hω hz (slotAt b i.val) l
  dsimp only at h
  rw [turn31_apply, h, ht, hl, hc]
  exact phase_product hp _ _

end RFT31.OriginalSix.Pilot
