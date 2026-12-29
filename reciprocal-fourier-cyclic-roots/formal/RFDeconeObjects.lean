module

public import RFDeconeReconstruction
public import RFDeconeCritical

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Original decone, actual label inverses and actual original
logarithmic form. The weight argument is allowed to move. -/
structure Original (Q : Frame D) (w : I → ℂ) (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- Ambient functional of the normalized original solution. -/
  z : Ambient E A
  /-- Inverse form values of the normalized original solution. -/
  h : I → A
  gauge : z Q.α = 1
  reciprocal : ∀ i, z (D.ell i) * h i = 1
  critical : dlog D w h = 0

/-- The ordinary chart s ≠ 0. No extra normal guard here. -/
structure OpenChart (Q : Frame D) (B : Module.Basis ι ℂ Q.T)
    (w : I → ℂ) (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- Radius of the open chart solution. -/
  s : A
  /-- Inverse radius of the open chart solution. -/
  t : A
  /-- Tangent coordinates of the open chart solution. -/
  x : ι → A
  /-- Scaled reciprocal coordinates of the open chart solution. -/
  d : I → A
  unit : s * t = 1
  regular : ∀ i, pole Q B s x i * d i = 1
  first : radialRow Q B w s x d = 0
  other : ∀ k, angleRow Q B w s d k = 0

variable {w : I → ℂ}

theorem original_ext (p q : Original P w S) (hz : p.z = q.z) (hh : p.h = q.h) : p = q := by
  cases p
  cases q
  cases hz
  cases hh
  rfl

theorem chart_ext (p q : OpenChart P b w S)
    (hs : p.s = q.s) (ht : p.t = q.t) (hx : p.x = q.x) (hd : p.d = q.d) : p = q := by
  cases p
  cases q
  cases hs
  cases ht
  cases hx
  cases hd
  rfl

theorem anchor_inverse (p : OpenChart P b w S) : p.d P.a = 1 := by
  simpa only [pole, ite_eq_left P.anchor, turn, P.tangent_anchor, zero_smul,
    Finset.sum_const_zero, add_zero, one_mul] using p.regular P.a

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
