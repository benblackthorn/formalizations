module

public import Cyc22SquareSlack
public import Cyc22ActualPositiveTransformCRT
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Finite set of residues modulo eleven. -/
abbrev Keys := Finset (ZMod 11)

/-- Original labels of one parity. -/
@[expose] def side (U : Shore) (s : Fin 2) : Shore :=
  U.filter fun i => c22ActualSiteParity i = s

/-- Residues at this parity, with no change of representatives. -/
@[expose] def keys (U : Shore) (s : Fin 2) : Keys :=
  (side U s).image c22ActualSiteResidue

theorem site_key (i : Fin 22) :
    c22ActualSiteAtCRT (c22ActualSiteParity i) (c22ActualSiteResidue i) = i :=
  c22ActualSiteCRTEquiv.left_inv i

theorem parity_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  have h := s.isLt
  have hv : s.val = 0 ∨ s.val = 1 := by omega
  exact hv.imp (fun he => Fin.ext he) (fun he => Fin.ext he)

theorem mem_keys {U : Shore} {s : Fin 2} {x : ZMod 11} :
    x ∈ keys U s ↔ c22ActualSiteAtCRT s x ∈ U := by
  rw [keys,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hi
    rw [← hp,site_key]
    exact hu
  · intro hi
    exact ⟨_,Finset.mem_filter.mpr ⟨hi,c22ActualSiteAtCRT_parity s x⟩,
      c22ActualSiteAtCRT_residue s x⟩

theorem key_count (U : Shore) (s : Fin 2) : (keys U s).card = (side U s).card := by
  refine Finset.card_image_of_injOn ?_
  intro i hi j hj he
  have hp := (Finset.mem_filter.mp (show i ∈ side U s from hi)).2
  have hq := (Finset.mem_filter.mp (show j ∈ side U s from hj)).2
  exact c22ActualSiteCRTEquiv.injective (Prod.ext (hp.trans hq.symm) he)

theorem key_union (U : Shore) :
    keys U 0 ∪ keys U 1 = U.image c22ActualSiteResidue := by
  rw [keys,keys,← Finset.image_union]
  apply congrArg (Finset.image c22ActualSiteResidue)
  apply Finset.ext
  intro i
  rw [Finset.mem_union,side,side,Finset.mem_filter,Finset.mem_filter]
  constructor
  · exact fun h => h.elim (fun t => t.1) (fun t => t.1)
  · intro h
    exact (parity_cases (c22ActualSiteParity i)).imp (fun t => ⟨h,t⟩) (fun t => ⟨h,t⟩)

private theorem even_side (U : Shore) :
    side U 0 = U.filter fun i => i.val % 2 = 0 := by
  apply Finset.ext
  intro i
  rw [side,Finset.mem_filter,Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

private theorem odd_side (U : Shore) :
    side U 1 = U.filter fun i => ¬ i.val % 2 = 0 := by
  apply Finset.ext
  intro i
  rw [side,Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro _
  have hm := Nat.mod_lt i.val (by decide : 0 < 2)
  rw [Fin.ext_iff]
  change i.val % 2 = 1 ↔ ¬ i.val % 2 = 0
  omega

theorem key_total (U : Shore) :
    (keys U 0).card + (keys U 1).card = U.card := by
  rw [key_count,key_count,even_side,odd_side]
  exact Finset.card_filter_add_card_filter_not _

theorem key_majority (U : Shore) :
    max (keys U 0).card (keys U 1).card = majority U := by
  rw [key_count,key_count,even_side,odd_side,majority]

theorem distinct_residues (U : Shore) :
    (U.image c22ActualSiteResidue).card = (U.image residue).card := by
  calc
    _ = ((U.image c22ActualSiteResidue).image ZMod.val).card :=
      (Finset.card_image_of_injective _ (ZMod.val_injective 11)).symm
    _ = _ := by
      rw [Finset.image_image]
      have he : ZMod.val ∘ c22ActualSiteResidue = residue :=
        funext c22ActualSiteResidue_val
      rw [he]

theorem key_inter (U : Shore) :
    (keys U 0 ∩ keys U 1).card = doubles U := by
  have h := Finset.card_union_add_card_inter (keys U 0) (keys U 1)
  rw [key_union,distinct_residues,key_total] at h
  unfold doubles
  omega

theorem key_sizes (U : Shore) :
    (keys U 0 ∪ keys U 1).card + doubles U = U.card := by
  rw [← key_inter,Finset.card_union_add_card_inter,key_total]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
