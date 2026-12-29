module

import Cyc22ErasePinRead
import Cyc22EraseLinesFactor
public import Cyc22EraseSegreOverlap

public section

/- One marked map from each original saturated gauge to a principal
   overlap. Its existence is not inferred from agreement on a point. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped BigOperators Classical
open Transfer Transfer.Residue

attribute [local irreducible] roster

variable {S : Type} [CommRing S] [Algebra ℂ S] {q : ℂ}
variable {F : G → G → S} {coeff : G × G → ℂ} {k : ↥(roster q)}
variable {p : S →ₐ[ℂ] ℂ}

/-- Principal Segre chart with a marked point and comparison to the moving patch. -/
structure SegreWindow (F : G → G → S) (k : ↥(roster q)) (p : S →ₐ[ℂ] ℂ) where
  /-- Underlying type of the window algebra. -/
  T : Type
  /-- Commutative ring structure of the window algebra. -/
  [ringT : CommRing T]
  /-- Complex algebra structure of the window ring. -/
  [algT : Algebra ℂ T]
  /-- First marked line defining the Segre window. -/
  h : G → ℂ
  /-- Second marked line defining the Segre window. -/
  w : G → ℂ
  line : Lines q k.val.1 k.val.2 h w
  /-- Gauge choice on the marked pair of lines. -/
  c : Choice q k h w
  /-- Map from the ambient algebra into the window. -/
  ρ : S →ₐ[ℂ] T
  /-- Map from the gauge special fibre into the window. -/
  φ : special c →ₐ[ℂ] T
  /-- Complex point of the window algebra. -/
  t : T →ₐ[ℂ] ℂ
  loc : Principal ρ (F c.L c.I)
  mark : ∀ x, t (ρ x) = p x
  site : Site c (t.comp φ)
  rows : OverlapRows c F ρ φ

theorem local_data (hq : IsPrimitiveRoot q 22) {h w : G → ℂ}
    (line : Lines q k.val.1 k.val.2 h w) (rad : Radial q k.val.1 k.val.2) :
    ∃ a, radialData q k h w a := by
  obtain ⟨ca,cv,_⟩ := (member q k.val.1 k.val.2).mp k.property
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [ca]; decide)
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < k.val.2.card by rw [cv]; decide)
  obtain ⟨b,⟨pin,test⟩,_⟩ := RadialBlock.Pin.original hq k line ⟨i,hi⟩ ⟨l,hl⟩
  refine ⟨wave q (RadialBlock.fill q k.val.2 h b),?_⟩
  exact (RadialBlock.fixed hq).mpr ⟨b,rfl,line,pin.2,test.mp rad⟩

theorem window_fields (hq : IsPrimitiveRoot q 22)
    (gen : Function.Surjective (segreMap F)) (section_one : reference F coeff = 1)
    (rad : Radial q k.val.1 k.val.2) (win : SegreWindow F k p) :
    SegreRead F k p ∧ ∀ x : S, p x = 0 → ∃ a : S, p a ≠ 0 ∧ a*x = 0 := by
  rcases win with @⟨T,ringT,algT,h,w,line,c,ρ,φ,t,loc,mark,site,rows⟩
  let : CommRing T := ringT
  let : Algebra ℂ T := algT
  obtain ⟨a,data⟩ := local_data (k := k) hq line rad
  obtain ⟨e,sel⟩ := projector site (marks_of_lines (k := k) hq line) hq data
  exact ⟨image_of_overlap loc mark rows site line,
    local_on_overlap gen section_one loc mark rows sel⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
