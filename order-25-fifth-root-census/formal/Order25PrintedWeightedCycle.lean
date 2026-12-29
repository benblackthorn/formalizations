module

public import Order25WeightedOrderedOrbit
public import Order25TransparentRoutedSuccessor
import Order25LinesTone
import Mathlib.Data.Fintype.Card

/-! Relate a nonzero fixed mode of the primary action to the product around its cycle. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (Rays)
open Spectral (Grid)
open LegendrePairs.Order25.WeightedOrbit
open LegendrePairs.Order25.Lines (tone tone_add tone_zero tone_one tone_ne_zero)

private def predecessor (P : Rays) (i : Grid) : Grid :=
  let k := i.1.2 - i.2.1
  let s := (P i.1.2).symm (P i.1.2 i.1.1 - i.2.2)
  ((s,k), (i.2.1,P k i.1.1 - P k s))

private theorem predecessor_left (P : Rays) :
    Function.LeftInverse (predecessor P) (routedSuccessor P) := by
  rintro ⟨⟨s,k⟩,⟨x,e⟩⟩
  let r := (P k).symm (P k s + e)
  let j := k+x
  change predecessor P ((r,j),(j-k,P j r-P j s)) = ((s,k),(x,e))
  have hx : j-k=x := by dsimp [j]; ring
  have hk : j-x=k := by dsimp [j]; ring
  have hs : (P j).symm (P j r - (P j r-P j s)) = s := by
    rw [show P j r - (P j r-P j s) = P j s by ring,
      Equiv.symm_apply_apply]
  have he : P k r-P k s = e := by
    dsimp [r]
    rw [Equiv.apply_symm_apply]
    ring
  rw [hx]
  change (((P j).symm (P j r-(P j r-P j s)),j-x),
    (x,P (j-x) r-P (j-x) ((P j).symm (P j r-(P j r-P j s))))) =
    ((s,k),(x,e))
  rw [hs,hk,he]

/-- Exactly the printed T₁, expressed in the native frequency order
((s,k),(x,−d)). No affine or ordered pair substitutions are made. -/
def printedT1 (P : Rays) : Equiv.Perm Grid := by
  have inj := (predecessor_left P).injective
  exact Equiv.ofBijective (routedSuccessor P)
    ⟨inj, Finite.surjective_of_injective inj⟩

theorem printedT1_read (P : Rays) (i : Grid) :
    printedT1 P i = along P i :=
  routedSuccessor_read P i

private theorem tone_sum {α : Type*} (s : Finset α) (a : α → F) :
    tone (∑ i ∈ s, a i) = ∏ i ∈ s, tone (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tone_zero]
  | @insert h s hmem ih =>
      rw [Finset.sum_insert hmem, Finset.prod_insert hmem, tone_add, ih]

/-- On the actual T₁ orbit of z, all native charges appear exactly once,
including the closing edge. This is not a global spectral count. -/
theorem printedT1_cycle_nontrivial_iff (P : Rays) (D : PhaseTable) (z : Grid) :
    let C := orderedOrbit (printedT1 P) z
    (∃ v : Solutions (orbitNext (printedT1 P) z)
      (fun y => tone (charge P D y.val)), v ≠ 0) ↔
      (∑ i : Fin (C.1+1), charge P D (C.2.site i).val) = 0 := by
  let C := orderedOrbit (printedT1 P) z
  rw [cycle_nontrivial_iff C.2 (fun y => tone_ne_zero (charge P D y.val))]
  change (∏ i : Fin (C.1+1), tone (charge P D (C.2.site i).val)) = 1 ↔ _
  rw [← tone_sum]
  exact ⟨tone_one, fun h => by rw [h, tone_zero]⟩

/-- A zero-gain original T₁ cycle contributes exactly one scalar direction. -/
def printedT1CycleOne (P : Rays) (D : PhaseTable) (z : Grid)
    (zeroGain : let C := orderedOrbit (printedT1 P) z
      (∑ i : Fin (C.1+1), charge P D (C.2.site i).val) = 0) :
    Solutions (orbitNext (printedT1 P) z)
      (fun y => tone (charge P D y.val)) ≃ₗ[ℂ] ℂ := by
  let C := orderedOrbit (printedT1 P) z
  apply cycleOneEquiv C.2 (fun y => tone_ne_zero (charge P D y.val))
  change (∏ i : Fin (C.1+1), tone (charge P D (C.2.site i).val)) = 1
  rw [← tone_sum, zeroGain, tone_zero]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
