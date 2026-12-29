module

public import Cyc22DigitsLabelCentralFlatJetDuoFixedRead

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

variable {r a : F}

theorem pulled_duo (ha : a ≠ 0)
    (m : Duo (changeKey r a u) (changeKey r a v) (changeKey r a h)
      (changeKey r a k) (changeKeys r a shiftNeg)) : Duo u v h k shiftNeg := by
  refine ⟨mt (congrArg (changeKey r a)) m.uv,mt (congrArg (changeKey r a)) m.hk,
    mt (congrArg (changeKey r a)) m.uh,mt (congrArg (changeKey r a)) m.uk,
    mt (congrArg (changeKey r a)) m.vh,mt (congrArg (changeKey r a)) m.vk,
    mt (change_mem r ha).mpr m.un,mt (change_mem r ha).mpr m.vn,
    mt (change_mem r ha).mpr m.hn,mt (change_mem r ha).mpr m.kn,
    by decide,by decide⟩

theorem four_image (r a u v h k : F) :
    changeKeys r a {u,v,h,k} =
      {changeKey r a u,changeKey r a v,changeKey r a h,changeKey r a k} := by
  simp [changeKeys]

theorem delayed_columns (q : C22ProjectiveRoot) (r : F) (ha : a ≠ 0)
    (m : Duo u v h k (changeKeys r a shiftNeg))
    (hl : ({u,v,h,k} : Keys) = changeKeys r a shiftMarked) :
    ColumnJets q u v h k (changeKeys r a shiftNeg) := by
  have sur : Function.Surjective (changeKey r a) := (changeEquiv r ha).surjective
  obtain ⟨U,rfl⟩ := sur u
  obtain ⟨V,rfl⟩ := sur v
  obtain ⟨H,rfl⟩ := sur h
  obtain ⟨K,rfl⟩ := sur k
  rw [← four_image] at hl
  have hf : ({U,V,H,K} : Keys) = shiftMarked :=
    Finset.image_injective (change_inj r ha) hl
  have mp := pulled_duo ha m
  obtain ⟨i,hi⟩ := choose_drift (duo_sum_fixed mp hf).2 (shifted_kinds mp hf)
  refine ⟨i,?_⟩
  intro y t A B hy ht w
  apply hi y t
  apply restore_drift
  exact fixed_drift (start_clean y hy) (start_clean y ht) (start_mean y) mp hf
    (pull_duo r ha (integral_duo hy ht m w))

/-- All choices are fixed from the four original marked
sites and the singleton sign word before the two triples
or the channel signals are quantified. -/
theorem five_jets (q : C22ProjectiveRoot) : FiveJets q := by
  intro u v h k N m hc
  by_cases h₀ : singletonMoment N u v h k 0 = 0
  · by_cases h₁ : singletonMoment N u v h k 1 = 0
    · obtain ⟨r,a,ha,rfl,hl⟩ := m.delay_shape hc h₀ h₁
      exact delayed_columns q r ha m hl
    exact duo_ordinary m q h₁
  exact duo_inert m q h₀

theorem five_fixed (q : C22ProjectiveRoot) : Filled q 4 :=
  four_filled (jets_rates (five_jets q))

theorem four_count (q : C22ProjectiveRoot) :
    SectorCheck q 4 ↔ (sectorMasks q 4).card = 338800 :=
  jets_checkpoint (five_jets q)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
