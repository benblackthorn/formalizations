module

public import RFChartRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The actual value of L on the tangent coordinate tuple x after
extension of scalars. All test algebras are allowed, including fat points. -/
noncomputable abbrev turn (x : ι → S) (L : Module.Dual ℂ E) : S :=
  ∑ k, L (b k) • x k

/-- Form evaluated on the distinguished direction plus the tangent correction. -/
noncomputable abbrev ray (x : ι → S) (i : I) : S :=
  algebraMap ℂ S (D.ell i P.v) + turn P b x (D.ell i)

/-- Denominator for a circuit or exterior inverse variable in the chart. -/
noncomputable abbrev pole (s : S) (x : ι → S) (i : I) : S :=
  if i ∈ D.R then 1 + turn P b x (D.row i)
  else algebraMap ℂ S (D.ell i P.u) + s * ray P b x i

/-- dᵢ is the inverse of pole i, enforced separately. -/
noncomputable abbrev normalRow (w : I → ℂ) (x : ι → S) (d : I → S) : S :=
  ∑ i ∈ D.Rᶜ, w i • (ray P b x i * d i)

/-- Circuit weight sum plus the radius times the normal row. -/
noncomputable abbrev radialRow (w : I → ℂ) (s : S) (x : ι → S) (d : I → S) : S :=
  algebraMap ℂ S (∑ i ∈ D.R, w i) + s * normalRow P b w x d

/-- Angular row in a tangent basis direction with the exterior terms scaled by radius. -/
noncomputable abbrev angleRow (w : I → ℂ) (s : S) (d : I → S) (k : ι) : S :=
  (∑ i ∈ D.R, (w i * D.row i (b k)) • d i) +
    s * ∑ j ∈ D.Rᶜ, (w j * D.ell j (b k)) • d j

/-- Two scalar positions, tangent positions and inverse positions. -/
abbrev Index (I ι : Type*) := Bool ⊕ (ι ⊕ I)

/-- Radius read from the chart assignment. -/
abbrev radial (z : Index I ι → S) := z (.inl false)
/-- Inverse guard variable read from the chart assignment. -/
abbrev guardInv (z : Index I ι → S) := z (.inl true)
/-- Tangent entries read from the chart assignment. -/
abbrev coords (z : Index I ι → S) (k : ι) := z (.inr (.inl k))
/-- Inverse entries read from the chart assignment. -/
abbrev invs (z : Index I ι → S) (i : I) := z (.inr (.inr i))

/-- This *local* open inverts the special normal factor, frozen even
when w moves. It must not be used as the entire perturbed arrangement. -/
noncomputable abbrev rows (w : I → ℂ) (z : Index I ι → S) : Index I ι → S :=
  Sum.elim
    (fun tag : Bool => if tag then normalRow P b D.w (coords z) (invs z) * guardInv z - 1
      else radialRow P b w (radial z) (coords z) (invs z))
    (Sum.elim (angleRow P b w (radial z) (invs z))
      (fun i => pole P b (radial z) (coords z) i * invs z i - 1))

theorem rows_iff (w : I → ℂ) (z : Index I ι → S) :
    (∀ j, rows P b w z j = 0) ↔
      radialRow P b w (radial z) (coords z) (invs z) = 0 ∧
      normalRow P b D.w (coords z) (invs z) * guardInv z = 1 ∧
      (∀ k, angleRow P b w (radial z) (invs z) k = 0) ∧
      ∀ i, pole P b (radial z) (coords z) i * invs z i = 1 := by
  constructor
  · intro h
    exact ⟨h (.inl false), sub_eq_zero.mp (h (.inl true)),
      fun k => h (.inr (.inl k)), fun i => sub_eq_zero.mp (h (.inr (.inr i)))⟩
  · rintro ⟨hr, hg, ha, hp⟩ (b' | (k | i))
    · cases b'
      · exact hr
      · exact sub_eq_zero.mpr hg
    · exact ha k
    · exact sub_eq_zero.mpr (hp i)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
