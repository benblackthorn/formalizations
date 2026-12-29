module

public import RFT21FaceStatement
import RFT21FullFace

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Native

/-- Bind every abstract statement parameter; the native proof picks the
standard character equality instance, which is subsingleton. -/
theorem full_face_conforms (G : Type) [AddCommGroup G] [Fintype G]
    [d : DecidableEq (AddChar G ℂ)] : claim G := by
  let atDec (c : DecidableEq (AddChar G ℂ)) : Prop := @claim G _ _ c
  have h : atDec (Classical.decEq _) := by
    classical
    exact Endpoint.full_face G
  exact (congrArg atDec (Subsingleton.elim (Classical.decEq _) d)).mp h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Native
