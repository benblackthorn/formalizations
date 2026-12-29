module

public import Cyc22PaleyBandEightTieBoth
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

/-- Residue in the fifth-power level opposite the given unit. -/
abbrev Other (u : UnitKey) := ↥(layer5 (-(u.val^5)))
/-- Ordered unit and an opposite-level residue. -/
abbrev Marks := Σ u : UnitKey, Other u
/-- Origins, row parity, unit scale and opposite-level marks. -/
abbrev LevelTag := (F × F) × Bool × UnitKey × Marks
/-- Origins, row parity and two unit keys for the cross family. -/
abbrev CrossTag := (F × F) × Bool × UnitKey × UnitKey

/-- Original masks obtained by translating the hole and column sets. -/
@[expose] def original (y z : F) (b : Bool) (K : Keys) (u v : F) :=
  labels y b false K (move z (holes u v)) (move z (removeFifth v))

/-- Mask with row keys from a punctured fifth-power level. -/
@[expose] def levelMask (p : LevelTag) : Masks :=
  original p.1.1 p.1.2 p.2.1 (removeFifth (-p.2.2.1.val))
    p.2.2.2.1.val p.2.2.2.2.val

/-- Mask with row keys from the exceptional four-point pattern. -/
@[expose] def crossMask (p : CrossTag) : Masks :=
  original p.1.1 p.1.2 p.2.1 (exceptional p.2.2.1.val)
    p.2.2.2.val (-p.2.2.2.val)

theorem other_ok {u : UnitKey} (v : Other u) : Opposed u.val v.val :=
  ⟨unit_key u,mem_layer5.mp v.property⟩

theorem marks_card : Fintype.card Marks = 50 := by
  have hc (u : UnitKey) : Fintype.card (Other u) = 5 := by
    change Fintype.card ↥(layer5 (-(u.val^5))) = 5
    rw [Fintype.card_coe,layer5_card (flip_sign (fifth_sign _ (unit_key u)))]
  change Fintype.card (Σ u : UnitKey, Other u) = 50
  rw [Fintype.card_sigma]
  simp [hc]

theorem level_tag_card : Fintype.card LevelTag = 121000 := by
  simp only [LevelTag,Fintype.card_prod,Fintype.card_bool,
    ZMod.card,unit_card,marks_card]

theorem cross_tag_card : Fintype.card CrossTag = 24200 := by
  simp only [CrossTag,Fintype.card_prod,Fintype.card_bool,
    ZMod.card,unit_card]

theorem read_original {y z y' z' s t u u' v v' : F} {b b' : Bool} {K L : Keys}
    (hs : s ≠ 0) (ht : t ≠ 0) (d : Opposed u v) (d' : Opposed u' v')
    (hk : OffsetRow s K u v) (hl : OffsetRow t L u' v')
    (he : original y z b K u v = original y' z' b' L u' v') :
    y = y' ∧ z = z' ∧ b = b' ∧ K = L ∧ s = t ∧ u = u' ∧ v = v' := by
  obtain ⟨hy,hb,hK,hH,hN⟩ := tie_inj
    (marks_shape hs d hk z) (marks_shape ht d' hl z') he
  obtain ⟨hz,hu,hv⟩ := recover_marks d d' hH hN
  have hm := marks_sum hs hk
  rw [hK,marks_sum ht hl] at hm
  exact ⟨hy,hz,hb,hK,hm.symm,hu,hv⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
