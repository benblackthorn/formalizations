module

public import RFT31OrientChoice
public import RFT31OrientWeights
public import RFT31WindowResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

variable {ω : ℂ} {a : ℕ} {V : Chart 26}

theorem preserveProper (hu : a.Coprime 4680)
    {S : Finset (ZMod 26)} (hS : S ≠ Finset.univ) :
    S.image (moveLabel a) ≠ Finset.univ := by
  intro he
  apply hS
  ext k
  refine ⟨fun _ => Finset.mem_univ _,fun _ => ?_⟩
  have hk : moveLabel a k ∈ S.image (moveLabel a) := by rw [he]; exact Finset.mem_univ _
  obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hk
  exact labelInjective hu h ▸ hj

theorem withinWindow (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    (hc : grouped V ω) : checked V ω := by
  intro t ht hn S hS hU r hr hl he
  have hp : IsOfFinOrder t :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨4680,by decide,universalPower ht⟩
  obtain ⟨b,hu,hb,hc'⟩ := orientPower (IsPrimitiveRoot.orderOf t) hp.orderOf_pos
  exact hc _ (orderInList ht hn) _ hc' (S.image (moveLabel b))
    (hS.image (moveLabel b)) (preserveProper hu hU)
    r hr hl (moveLevel hv hw ht hu hb (S := S) (r := r) he)

/-- Exactly 35 parameter orientations suffice at one fixed primitive
Fourier labelling to exclude all torsion levels off the twelfth roots. -/
theorem groupedWindow : groupedReduction := by
  intro V ω hv hw
  constructor
  · exact fun hc => finiteWindow V ω hv hw (withinWindow hv hw hc)
  · intro h m hm t ht
    obtain ⟨hf,hn⟩ := candidateOrder hm ht
    exact h.1 t hf hn

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
