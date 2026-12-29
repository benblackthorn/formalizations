module

public import Cyc22DigitsLabelCentralFlatQuadSevenGlyph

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

open Unwind

variable {s t : Tile} {K L A B : Keys} {a d x w : F}

/-- Pair of Boolean scale choices. -/
abbrev Mode := Bool × Bool

/-- Keys common to the two derived tile columns. -/
abbrev Tile.nKeys (s : Tile) := s.D ∩ s.J
/-- Keys missing from both derived tile columns. -/
abbrev Tile.pKeys (s : Tile) := (s.D ∪ s.J)ᶜ

/-- true selects all slopes, false selects 1 through 5.
Only the full direction requires a nonzero linear covariant. -/
abbrev Ready (s : Tile) (m : Mode) :=
  HasSize s.Y ∧ HasSize s.T ∧ HasSize s.nKeys ∧ HasSize s.pKeys ∧
  turn s.Y 2 ≠ 0 ∧ turn s.T 2 ≠ 0 ∧ turn s.nKeys 2 ≠ 0 ∧
  (m.1 = true → axis s.Y s.T ≠ 0) ∧
  (m.2 = true → axis s.nKeys s.pKeys ≠ 0)

theorem nonzero_axis (h : axis K L ≠ 0) : axis L K ≠ 0 := by
  intro hz
  by_cases hm : mid K = mid L
  · rw [axis,hm,sub_self,ite_eq_right (not_not.mpr rfl)] at hz
    have hn : turn L 3 = 0 := by
      by_contra he
      rw [ite_eq_left he] at hz
      exact pow_ne_zero 7 he hz
    rw [ite_eq_right (not_not.mpr hn)] at hz
    have hk : turn K 3 = 0 := by
      by_contra he
      exact pow_ne_zero 7 he hz
    apply h
    rw [axis,hm,sub_self,ite_eq_right (not_not.mpr rfl),hk,
      ite_eq_right (not_not.mpr rfl),hn]; decide
  rw [axis,ite_eq_left (sub_ne_zero.mpr hm)] at hz
  exact sub_ne_zero.mpr hm hz

theorem Tile.flip_keys (s : Tile) : s.flip.nKeys = s.nKeys ∧ s.flip.pKeys = s.pKeys :=
  ⟨Finset.inter_comm _ _,congrArg (fun S : Keys => Sᶜ) (Finset.union_comm _ _)⟩

theorem Ready.flip {m : Mode} (h : Ready s m) : Ready s.flip m := by
  obtain ⟨hy,ht,hn,hp,hyr,htr,hnr,hya,hna⟩ := h
  unfold Ready
  rw [s.flip_keys.1,s.flip_keys.2]
  exact ⟨ht,hy,hn,hp,htr,hyr,hnr,fun he => nonzero_axis (hya he),hna⟩

theorem Ready.travel {m : Mode} (h : Ready s m) (x w : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    marks (changeKeys x a s.Y) (changeKeys x a s.T)
      (changeKeys w d s.D) (changeKeys w d s.J) = s.stamp :=
  move_marks h.2.2.1 h.2.2.2.1 h.1 h.2.1 x w ha hd

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
