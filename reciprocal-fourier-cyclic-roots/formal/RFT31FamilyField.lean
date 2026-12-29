module

public import RFT31FamilyStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ω : ℂ} {v x w : ZMod n → ℂ}
variable {K : Subfield ℂ}

theorem frequency_mem (s : ℕ) (ω : ℂ) : ω ∈ colorField s ω :=
  Subfield.subset_closure (Or.inl rfl)

omit [NeZero n] in
theorem row_mem (hv : fixedOrder v (3 ^ (s+1))) (ω : ℂ) (j : ZMod n) :
    v j ∈ colorField s ω :=
  Subfield.subset_closure (Or.inr (hv.2 j))

theorem profile_mem (hv : fixedOrder v (3 ^ (s+1))) (ω : ℂ) (k : ZMod n) :
    profile ω v k ∈ colorField s ω := by
  let K := colorField s ω
  have hc (h : ZMod n) : character ω k h ∈ K :=
    K.pow_mem (K.pow_mem (frequency_mem s ω) _) _
  have hl (h : ZMod n) : lag v h ∈ K :=
    K.sum_mem fun j _ => K.div_mem (row_mem hv ω (j+h)) (row_mem hv ω j)
  exact K.sum_mem fun h _ => K.mul_mem (hc h) (hl h)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily
