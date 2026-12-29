module

public import RFT31AnchorLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {w x : ZMod n → ℂ} {ω : ℂ}

/-- Pooled is not a constant profile over ℂ. It becomes 2 on reduction. -/
theorem pool (K : Subfield ℂ) (n : ℕ) :
    compatible K (pooled (n := n)) := by
  intro q a m hq ha hn P hp hP k l _
  let : P.IsPrime := hp
  let : CharP (↥(integers K) ⧸ P) q := char_at hq P hp hP
  have hd : q ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ha.ne') _
  have hz : (n : ↥(integers K) ⧸ P) = 0 := (CharP.cast_eq_zero_iff _ q n).mpr hd
  let W (i : ZMod n) : integers K := if i = 0 then 2 else 2 * ((n : integers K) + 1)
  have hw (i : ZMod n) : (W i : ℂ) = pooled i := by
    change (integers K).subtype (W i) = _
    unfold W pooled
    split <;> simp only [map_ofNat, map_mul, map_add, map_natCast, map_one]
  have hc (i : ZMod n) : Ideal.Quotient.mk P (W i) = 2 := by
    unfold W
    split <;> simp only [map_ofNat, map_mul, map_add, map_natCast, map_one, hz, zero_add, mul_one]
  exact ⟨W k, W l, hw k, hw l, (hc k).trans (hc l).symm⟩

theorem complement (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    (hx : torsion x) (hw : ∀ k, profile ω x k ∈ K) :
    compatible K (opposite ω x) :=
  subtract (pool K n) (individual hω hk hx hw)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor
