module

public import Cyc22TwelveSite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Literally one majority parity of size seven and two minority residues. -/
structure RowFrame (U : Shore) where
  /-- Parity of the major row block. -/
  e : Fin 2
  /-- Translation used to normalize the row pair. -/
  t : K
  /-- Scale used to normalize the row pair. -/
  w : K
  unit : w ≠ 0
  size : U.card = 9
  major : (keys U e).card = 7
  pair : keys U (opp e) = {t,t+w}

theorem row_frame {U : Shore} (h9 : U.card = 9) (h7 : majority U = 7) :
    Nonempty (RowFrame U) := by
  have htotal := key_total U
  have hmax := key_majority U
  have hsel : ∃ e : Fin 2, (keys U e).card = 7 ∧ (keys U (opp e)).card = 2 := by
    by_cases h : (keys U 0).card = 7
    · refine ⟨0, h, ?_⟩
      change (keys U 1).card = 2
      omega
    · refine ⟨1, ?_, ?_⟩
      · omega
      · change (keys U 0).card = 2
        omega
  obtain ⟨e,he,hp⟩ := hsel
  obtain ⟨x,y,hxy,heq⟩ := Finset.card_eq_two.mp hp
  refine ⟨⟨e,x,y-x,sub_ne_zero.mpr hxy.symm,h9,he,?_⟩⟩
  rw [show x + (y - x) = y by ring, heq]

namespace RowFrame
variable {U : Shore} (r : RowFrame U)

/-- Residues on the major side in normalized coordinates. -/
@[expose] def majorSites : Finset K := (keys U r.e).image (pull r.t r.w)
/-- Residues missing from the normalized major row block. -/
@[expose] def omissions : Finset K := r.majorSitesᶜ

theorem major_size : r.majorSites.card = 7 := by
  rw [majorSites, Finset.card_image_of_injective _ (pull_inj r.unit r.t), r.major]

theorem omitted_size : r.omissions.card = 4 := by
  rw [omissions, Finset.card_compl, major_size]
  simp [K, ZMod.card]

/-- Row labels comprising the normalized major sites and two Boolean choices. -/
abbrev Index := ↥r.majorSites ⊕ Bool

theorem major_mem (i : ↥r.majorSites) : push r.t r.w i.val ∈ keys U r.e := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp i.property
  rw [← he, push_pull r.unit]
  exact hx

/-- Original site assigned to each normalized row label. -/
@[expose] def raw : r.Index → ↥U
  | .inl i => ⟨site r.e (push r.t r.w i.val),mem_keys.mp (r.major_mem i)⟩
  | .inr b => ⟨site (opp r.e) (if b then r.t+r.w else r.t), by
      apply mem_keys.mp
      rw [r.pair]
      cases b <;> simp⟩

theorem raw_inj : Function.Injective r.raw := by
  intro i j h
  have hp := congrArg (fun a : ↥U => parity a.val) h
  have hr := congrArg (fun a : ↥U => residue a.val) h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [raw, residue_site] at hr
      exact congrArg Sum.inl (Subtype.ext (push_inj r.unit r.t hr))
    | inr j =>
      simp only [raw, parity_site] at hp
      exact (opp_ne r.e hp.symm).elim
  | inr i =>
    cases j with
    | inl j =>
      simp only [raw, parity_site] at hp
      exact (opp_ne r.e hp).elim
    | inr j =>
      have hn : r.t + r.w ≠ r.t := by
        intro e
        exact r.unit (add_left_cancel (e.trans (add_zero r.t).symm))
      cases i <;> cases j
      · rfl
      · change residue (site (opp r.e) r.t) = residue (site (opp r.e) (r.t+r.w)) at hr
        rw [residue_site, residue_site] at hr
        exact (hn hr.symm).elim
      · change residue (site (opp r.e) (r.t+r.w)) = residue (site (opp r.e) r.t) at hr
        rw [residue_site, residue_site] at hr
        exact (hn hr).elim
      · rfl

/-- Bijection from the normalized row labels to the selected row sites. -/
@[expose] def order : r.Index ≃ ↥U :=
  Equiv.ofBijective r.raw ((Fintype.bijective_iff_injective_and_card r.raw).mpr
    ⟨r.raw_inj, by simp [Index, r.major_size, r.size]⟩)

end RowFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
