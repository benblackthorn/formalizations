module

public import Cyc22DigitsLabelCentralFlatJetDuoTight

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

variable {q : C22ProjectiveRoot} {i : Fin 8} {p : Masks}

theorem half_same {U : Shore} (h : U.card = 11) :
    (Uᶜ).card = 11 ∧ bandMinority Uᶜ = bandMinority U ∧ doubles Uᶜ = doubles U := by
  have hc := shore_size U
  have hm := opposite_majority U
  have hd := opposite_doubles U
  unfold bandMinority
  omega

/-- Simultaneous complementation stays in the very same
sector and preserves rank. It need not preserve either
individual line statistic. -/
theorem other_sector (h : p ∈ sectorMasks q i) : other p ∈ sectorMasks q i := by
  obtain ⟨U,V⟩ := p
  obtain ⟨⟨hu,hv,hb,ho,he,hr,hk⟩,hs⟩ := sector_mem.mp h
  obtain ⟨hu',hb',_⟩ := half_same hu
  obtain ⟨hv',he',hr'⟩ := half_same hv
  change (Uᶜ,Vᶜ) ∈ sectorMasks q i
  refine sector_mem.mpr ⟨⟨hu',hv',by omega,by omega,by omega,by omega,
    (eleven_compl q hu hv).trans hk⟩,?_⟩
  simp only [sector,hb',he',hr']
  exact hs

/-- All masks in the sector have the zero line bin. -/
abbrev Filled (q : C22ProjectiveRoot) (i : Fin 8) :=
  ∀ p ∈ sectorMasks q i, lineBin q p = (0,0)

theorem Filled.joint (hf : Filled q i) (h : p ∈ sectorMasks q i) : Joint q p :=
  ⟨(live_sector h).mpr (hf _ h),
    (live_sector (other_sector h)).mpr (hf _ (other_sector h))⟩

theorem Filled.cost (hf : Filled q i) (f : Tariff) (w : ℤ) :
    (∑ p ∈ sectorMasks q i, taggedPrice q f w p) =
      ((sectorMasks q i).card : ℤ) * (f (0,0)+w) := by
  classical
  calc
    _ = ∑ _p ∈ sectorMasks q i, (f (0,0)+w) := by
      exact Finset.sum_congr rfl fun p hp => by rw [taggedPrice,ite_eq_left (hf.joint hp),hf p hp]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem three_filled (q : C22ProjectiveRoot) : Filled q 3 := by
  rintro ⟨U,V⟩ hm
  exact three_support hm

theorem three_checkpoint (q : C22ProjectiveRoot) :
    SectorCheck q 3 ↔ (sectorMasks q 3).card = 290400 := by
  constructor
  · intro hs
    have hm := hs (fun _ => 1) 0
    rw [(three_filled q).cost,show bill (rates 3) (fun _ => 1) 0 = 290400 by decide] at hm
    simp only [add_zero,mul_one] at hm
    omega
  intro hc f w
  rw [(three_filled q).cost,hc]
  change ((290400 : ℕ) : ℤ) * (f (0,0)+w) =
    290400*f (0,0)+0*f (1,0)+0*f (0,1)+0*f (2,1)+290400*w
  norm_num; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
