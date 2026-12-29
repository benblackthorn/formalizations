module

public import Cyc22DigitsLabelCentralFlatQuadSevenRestored
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

/-- Affine action represented by a nonzero multiplier and a shift. -/
abbrev action (x : F) (ha : a ≠ 0) : C22OrbitMotion := (Units.mk0 a ha,x)

/-- The affine law on negative and positive labels uses the
actual 22 positions, with no exchange of parities. -/
theorem act_words (x : F) (ha : a ≠ 0) (X Y : Keys) :
    c22OrbitMove (action x ha) 0 (evenFirst X Y) =
      evenFirst (changeKeys x a X) (changeKeys x a Y) := by
  have hread : ∀ i : Fin 22, c22ActualSiteResidue i = c22OrbitResidue i ∧
      (c22ActualSiteParity i = 0 ↔ c22OrbitParity i = 0) := by decide
  let f := c22OrbitEmbed (action x ha) 0
  ext j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective f.injective j
  have hpar : c22ActualSiteParity (f i) = 0 ↔ c22ActualSiteParity i = 0 := by
    rw [(hread (f i)).2,(hread i).2]
    change c22OrbitParity (c22OrbitMoveSite (action x ha) 0 i) = 0 ↔ _
    rw [c22OrbitMoveSite_parity,add_zero]
  have hkey : c22ActualSiteResidue (f i) = changeKey x a (c22ActualSiteResidue i) := by
    rw [(hread (f i)).1,(hread i).1]
    change c22OrbitResidue (c22OrbitMoveSite (action x ha) 0 i) = _
    rw [c22OrbitMoveSite_residue]
    exact add_comm (a * c22OrbitResidue i) x
  change f i ∈ (evenFirst X Y).map f ↔ _
  rw [Finset.mem_map']
  simp only [evenFirst,Finset.mem_filter,Finset.mem_univ,true_and,hkey,hpar]
  by_cases h : c22ActualSiteParity i = 0 <;> simp only [h,ite_true,ite_false,change_mem x ha]

theorem seven_rank (f : Frame Y T D J) :
    Singular q Y T D J ↔
      (c22OrderedFourierMinor q (evenFirst Tᶜ Y) (evenFirst Dᶜ J)).rank = 10 := by
  obtain ⟨hu,_⟩ := four_data true f.t f.y
  obtain ⟨hv,_,_⟩ := f.columns true
  exact (channels_iff (q := q) hu hv (f.fits true true)
    (place_sides true Tᶜ Y) (place_sides true Dᶜ J)).symm

theorem ride (f : Frame Y T D J) (h : Singular q Y T D J)
    (x w : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    Singular q (changeKeys x a Y) (changeKeys x a T)
      (changeKeys w d D) (changeKeys w d J) := by
  have e := c22OrderedFourierMinor_rank_move q (action x ha) (action w hd) 0 0
    (evenFirst Tᶜ Y) (evenFirst Dᶜ J)
  rw [act_words,act_words,changed_compl x ha,changed_compl w hd] at e
  exact (seven_rank (f.travel x w ha hd)).mpr (e.trans ((seven_rank f).mp h))

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
