module

import RFT41LogPresentation
public import RFLocalInterpolate
public import RFLocalNatural
public import RFLocalMark

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

theorem vanish_coords (z : Index I ι → S) (hz : ∀ j, rows P b D.w z j = 0) :
    radial z = 0 ∧ coords z = 0 := by
  obtain ⟨hr, hg, ha, hp⟩ := (rows_iff P b D.w z).mp hz
  rw [radialRow, D.balance, map_zero, zero_add] at hr
  have hs : radial z = 0 := by
    calc
      radial z = radial z * (normalRow P b D.w (coords z) (invs z) * guardInv z) := by
        rw [hg, mul_one]
      _ = 0 := by rw [← mul_assoc, hr, zero_mul]
  refine ⟨hs, (exceptional_coordinates P b (coords z) (invs z) ?_ ?_).1⟩
  · intro i hi
    simpa only [pole, ite_eq_left hi] using hp i
  · intro k
    simpa only [angleRow, hs, zero_mul, add_zero] using ha k

theorem same_root (z z' : Index I ι → S)
    (hz : ∀ j, rows P b D.w z j = 0) (hz' : ∀ j, rows P b D.w z' j = 0) :
    z = z' := by
  obtain ⟨hs, hx⟩ := vanish_coords P b z hz
  obtain ⟨hs', hx'⟩ := vanish_coords P b z' hz'
  obtain ⟨_, hg, _, hp⟩ := (rows_iff P b D.w z).mp hz
  obtain ⟨_, hg', _, hp'⟩ := (rows_iff P b D.w z').mp hz'
  have h₁ := hs.trans hs'.symm
  have h₂ := hx.trans hx'.symm
  have h₃ : invs z = invs z' := by
    funext i
    apply same_inverse (hp i)
    rw [h₁, h₂]
    exact hp' i
  funext j
  rcases j with (tag | (k | i))
  · cases tag
    · exact h₁
    · apply same_inverse hg
      rw [h₂, h₃]
      exact hg'
  · exact congrFun h₂ k
  · exact congrFun h₃ i

/-- The actual displayed equations, with their inverse variables, have
one solution on *every* test algebra. This detects nilpotents as well. -/
theorem universal (hk : D.normal P.u P.v ≠ 0) (z : Index I ι → S) :
    (∀ j, rows P b D.w z j = 0) ↔ z = algebraMap ℂ S ∘ marked P := by
  have h (j : Index I ι) : rows P b D.w (algebraMap ℂ S ∘ marked P) j = 0 := by
    have he := map_rows P b (Algebra.ofId ℂ S) D.w (marked P) j
    rw [marked_zero P b hk, map_zero] at he
    exact he.symm
  exact ⟨fun hz => same_root P b z _ hz h, fun he => he.symm ▸ h⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
