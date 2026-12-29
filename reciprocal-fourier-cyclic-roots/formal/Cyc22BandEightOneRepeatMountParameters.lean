module

public import Cyc22PaleyFourRadius
public import Cyc22BandEightOneRepeatNormalizedShape

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming fourRay → halfGapRep

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
local notation "keyResidue" => AdjFold.Twelve.residue

open AdjFold.Twelve (opp site parity residue site_of_coord parity_site residue_site)
open ZeroRepeat (omittedCols)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Optional negation of a residue by a Boolean sign. -/
@[expose] def applyKeySign (neg : Bool) (x : K) : K := if neg then -x else x

theorem applyKeySign_involutive (neg : Bool) : Function.Involutive (applyKeySign neg) := by
  cases neg <;> intro x <;> simp [applyKeySign]

/-- Normalized chart with separate row and column sign changes. -/
@[expose] def signedNormalizedChart (r c : Bool) (A : OneRepeatNormalizedChart) :
    OneRepeatNormalizedChart :=
  ⟨A.Z.image (applyKeySign r),applyKeySign c A.h,A.H.image (applyKeySign c)⟩

/-- Exact 26-table closure for the four sign choices. The row sign fixes
all accepted row sets, and the column sign exchanges the two B3 cases. -/
theorem normalizedAccepted_sign (r c : Bool) {A : OneRepeatNormalizedChart}
    (yes : A ∈ normalizedOneRepeatAccepted) :
    signedNormalizedChart r c A ∈ normalizedOneRepeatAccepted := by
  rcases normalized_accepted_shape A yes with h | h
  · rcases A with ⟨Z,t,H⟩
    change t = 0 ∧ Z.image (fun z : K => -z) = Z ∧ H.image (fun z : K => -z) = H at h
    rcases h with ⟨rfl,hZ,hH⟩
    have noSign : applyKeySign false = id := rfl
    have flip : applyKeySign true = fun z : K => -z := rfl
    cases r <;> cases c <;>
      simpa only [signedNormalizedChart,noSign,flip,Finset.image_id,id_eq,neg_zero,hZ,hH]
        using yes
  · have sub : normalizedOneRepeatB3 ⊆ normalizedOneRepeatAccepted := by decide +kernel
    apply sub
    simp only [normalizedOneRepeatB3,Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl
    · cases c
      · left
        cases r <;> rw [signedNormalizedChart,OneRepeatNormalizedChart.mk.injEq] <;> decide
      · right
        cases r <;> rw [signedNormalizedChart,OneRepeatNormalizedChart.mk.injEq] <;> decide
    · cases c
      · right
        cases r <;> rw [signedNormalizedChart,OneRepeatNormalizedChart.mk.injEq] <;> decide
      · left
        cases r <;> rw [signedNormalizedChart,OneRepeatNormalizedChart.mk.injEq] <;> decide

theorem image_compl_bijective (f : K → K) (hf : Function.Bijective f) (S : Finset K) :
    (Sᶜ).image f = (S.image f)ᶜ := by
  classical
  ext u
  obtain ⟨x,rfl⟩ := hf.surjective u
  constructor
  · intro left
    apply Finset.mem_compl.mpr
    intro right
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp left
    obtain ⟨b,hb,e'⟩ := Finset.mem_image.mp right
    have same : a = b := hf.injective (e.trans e'.symm)
    exact Finset.mem_compl.mp ha (same.symm ▸ hb)
  · intro right
    apply Finset.mem_image.mpr
    refine ⟨x,Finset.mem_compl.mpr ?_,rfl⟩
    intro hx
    exact Finset.mem_compl.mp right (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

theorem keySign_ends (neg : Bool) :
    ({-1,1} : Finset K).image (applyKeySign neg) = {-1,1} := by
  cases neg <;> decide

theorem signedChart_N (p c : Bool) (A : OneRepeatNormalizedChart) :
    (signedNormalizedChart p c A).N = A.N.image (applyKeySign c) := by
  rw [OneRepeatNormalizedChart.N,OneRepeatNormalizedChart.N,Finset.image_insert,
    normalizedEndpoints_read,keySign_ends]
  rfl

theorem signedChart_C (p c : Bool) (A : OneRepeatNormalizedChart) :
    (signedNormalizedChart p c A).C = A.C.image (applyKeySign c) := by
  have e := applyKeySign_involutive c
  simp only [OneRepeatNormalizedChart.C,Finset.image_insert,
    image_compl_bijective _ ⟨e.injective,e.surjective⟩,Finset.image_union,
    ← signedChart_N p c A,signedNormalizedChart]

/-- One row parity tag, one column parity tag, two centers, and two
canonical (unsigned) half-gap representatives. -/
abbrev OneRepeatMountParameters := Fin 2 × Fin 2 × K × K × Fin 5 × Fin 5

/-- Translation and dilation by the chosen half-gap representative. -/
@[expose] def mountRepeatAffine (c : K) (b : Fin 5) (x : K) : K := c+halfGapRep b*x

/-- Union of the major and minor layers on opposite parities. -/
@[expose] def mountRepeatLayers
    (b : Fin 2) (maj min : Finset K) : Shore :=
  maj.image (site b) ∪ min.image (site (opp b))

/-- Mount onto the two native parity layers, never quotienting by row or
column interchange. -/
@[expose] def mountOneRepeatChart (W : OneRepeatNormalizedChart × OneRepeatMountParameters) :
    Shore × Shore :=
  let (A,α,β,δ,c,b,d) := W
  (mountRepeatLayers α ((A.Zᶜ).image (mountRepeatAffine δ b))
       (({-1,1} : Finset K).image (mountRepeatAffine δ b)),
   mountRepeatLayers β (A.C.image (mountRepeatAffine c d))
       (A.N.image (mountRepeatAffine c d)))

theorem original_layers (S : Shore) (β : Fin 2) :
    mountRepeatLayers β (keys S β) (keys S (opp β)) = S := by
  classical
  ext u
  constructor
  · intro e
    rcases Finset.mem_union.mp e with big | small
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp big
      exact mem_keys.mp hx
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp small
      exact mem_keys.mp hx
  · intro hu
    have parityCases : parity u = β ∨ parity u = opp β := by
      generalize parity u = a
      fin_cases a <;> fin_cases β <;> decide
    rcases parityCases with p | p
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨keyResidue u,mem_keys.mpr ?_,?_⟩
      · change site _ (keyResidue u) ∈ S
        rwa [← p,site_of_coord]
      · rw [← p,site_of_coord]
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨keyResidue u,mem_keys.mpr ?_,?_⟩
      · change site _ (keyResidue u) ∈ S
        rwa [← p,site_of_coord]
      · rw [← p,site_of_coord]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
