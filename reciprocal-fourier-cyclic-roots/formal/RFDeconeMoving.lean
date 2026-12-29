module

public import RFDeconeNaturality
public import RFLocalBranch

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The last inverse uses the *moving* exterior sum. At the special
weights these are literally the previously studied polynomial rows. -/
noncomputable abbrev movingRows (w : I → ℂ) (z : Index I ι → S) : Index I ι → S :=
  Sum.elim
    (fun tag : Bool => if tag then normalRow P b w (coords z) (invs z) * guardInv z - 1
      else radialRow P b w (radial z) (coords z) (invs z))
    (Sum.elim (angleRow P b w (radial z) (invs z))
      (fun i => pole P b (radial z) (coords z) i * invs z i - 1))

theorem moving_iff (w : I → ℂ) (z : Index I ι → S) :
    (∀ j, movingRows P b w z j = 0) ↔
      radialRow P b w (radial z) (coords z) (invs z) = 0 ∧
      normalRow P b w (coords z) (invs z) * guardInv z = 1 ∧
      (∀ k, angleRow P b w (radial z) (invs z) k = 0) ∧
      ∀ i, pole P b (radial z) (coords z) i * invs z i = 1 := by
  constructor
  · intro h
    exact ⟨h (.inl false), sub_eq_zero.mp (h (.inl true)),
      fun k => h (.inr (.inl k)), fun i => sub_eq_zero.mp (h (.inr (.inr i)))⟩
  · rintro ⟨hr, hg, ha, hp⟩ (tag | (k | i))
    · cases tag
      · exact hr
      · exact sub_eq_zero.mpr hg
    · exact ha k
    · exact sub_eq_zero.mpr (hp i)

/-- Variation of the moving equations in the chosen weight direction. -/
noncomputable abbrev movingVariation (m : I → ℂ) (z : Index I ι → S) : Index I ι → S :=
  Sum.elim
    (fun tag : Bool => if tag then normalRow P b m (coords z) (invs z) * guardInv z
      else radialRow P b m (radial z) (coords z) (invs z))
    (Sum.elim (angleRow P b m (radial z) (invs z)) (fun _ => 0))

theorem moving_deform (m : I → ℂ) (ε : ℂ) (z : Index I ι → S) (j : Index I ι) :
    movingRows P b (D.deform m ε) z j =
      rows P b D.w z j + algebraMap ℂ S ε * movingVariation P b m z j := by
  rcases j with (tag | (k | i))
  · cases tag
    · exact radial_deform P b m ε (radial z) (coords z) (invs z)
    · change normalRow P b (D.deform m ε) (coords z) (invs z) * guardInv z - 1 =
        normalRow P b D.w (coords z) (invs z) * guardInv z - 1 +
          algebraMap ℂ S ε * (normalRow P b m (coords z) (invs z) * guardInv z)
      rw [normal_deform]
      ring
  · exact angle_deform P b m ε (radial z) (invs z) k
  · simp [movingRows, rows, movingVariation]

/-- Assignments annihilating every moving chart row. -/
abbrev Moving (w : I → ℂ) (A : Type*) [CommRing A] [Algebra ℂ A] :=
  {z : Index I ι → A // ∀ j, movingRows P b w z j = 0}

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
