module

public import RFT31CircleStatement
public import RFT31FamilyConnect
public import RFT31MinorPair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r a q : ℕ} {ω t : ℂ}
variable {v x : ZMod n → ℂ} {V X : Chart n}

variable {C : ℕ}

theorem frequency (C : ℕ) (ω : ℂ) : ω ∈ fieldOf C ω :=
  Subfield.subset_closure (Or.inl rfl)

theorem in_ring (hv : fixedOrder v C) (ω : ℂ) (k : ZMod n) :
    profile ω v k ∈ fieldOf C ω := by
  let K := fieldOf C ω
  have he (j : ZMod n) : v j ∈ K := Subfield.subset_closure (Or.inr (hv.2 j))
  have hc (h : ZMod n) : character ω k h ∈ K :=
    K.pow_mem (K.pow_mem (frequency C ω) _) _
  have hl (h : ZMod n) : lag v h ∈ K :=
    K.sum_mem fun j _ => K.div_mem (he (j+h)) (he j)
  exact K.sum_mem fun h _ => K.mul_mem (hc h) (hl h)

theorem each_graph (had : GraphFamily.lengthType n) (hω : IsPrimitiveRoot ω n)
    (hv : fixedOrder v C) (av : anchors ω v) : connected (fieldOf C ω) (profile ω v) :=
  GraphFamily.anchor_join
    (Anchor.individual hω (frequency C ω) (fixed_torsion hv) (in_ring hv ω))
    had av.1 av.2

theorem fixed_graphs (had : GraphFamily.lengthType n) (hω : IsPrimitiveRoot ω n)
    (hv : fixedOrder v C) (hx : fixedOrder x C) (hm : mating v x)
    (av : anchors ω v) (ax : anchors ω x) : certified C ω v := by
  have cv := each_graph had hω hv av
  have cx := each_graph had hω hx ax
  have go : connected (fieldOf C ω) (opposite ω v) := by
    rw [← opposite_profile hω (fixed_torsion hx) (fixed_torsion hv) hm]
    exact cx
  exact ⟨cv, go, from_known_opposite hω (frequency C ω)
    (fixed_torsion hv) hx hm (in_ring hx ω) cx⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
