module

public import Cyc22SquareFullEuler
public import RFC2pNewtonPhysicalLabels
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.C22PrimeNewton (Covered)

/-- The split may be ordered arbitrarily inside each group. -/
theorem split_even_count {U : Shore} (S : Split (p := 11) U) :
    S.a = (U.filter fun i => i.val % 2 = 0).card := by
  let f : Fin S.a ↪ Fin 22 :=
    ⟨fun i => (S.e (Sum.inl i)).val,
      fun _ _ h => Sum.inl.inj (S.e.injective (Subtype.ext h))⟩
  have h : Finset.univ.map f = U.filter fun i => i.val % 2 = 0 := by
    apply Finset.ext
    intro i
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨k,_,rfl⟩
      exact ⟨(S.e (Sum.inl k)).property,S.even k⟩
    · rintro ⟨hi,hp⟩
      obtain ⟨z,hz⟩ := S.e.surjective ⟨i,hi⟩
      cases z with
      | inl k => exact ⟨k,Finset.mem_univ _,congrArg Subtype.val hz⟩
      | inr k =>
        have he := S.odd k
        rw [hz] at he
        exact (zero_ne_one (hp.symm.trans he)).elim
  rw [← h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem split_majority {U : Shore} (S : Split (p := 11) U) :
    max S.a S.b = majority U := by
  have h := Finset.card_filter_add_card_filter_not (s := U) (fun i => i.val % 2 = 0)
  have hc := S.card
  have ha := split_even_count S
  unfold majority
  omega

theorem split_covered (V : Shore) (s : Fin 2) :
    Covered (fun j : ↥V => j.val.val % 11) (fun j => j.val.val % 2) (keys V s) s.val := by
  intro r hr
  refine ⟨⟨c22ActualSiteAtCRT s r,mem_keys.mp hr⟩,?_,?_⟩
  · exact (c22ActualSiteResidue_val (c22ActualSiteAtCRT s r)).symm.trans
      (congrArg ZMod.val (c22ActualSiteAtCRT_residue s r))
  · exact congrArg Fin.val (c22ActualSiteAtCRT_parity s r)

private theorem root_negative (q : C22ProjectiveRoot) :
    -c22ActualCRTPrimeRoot q = q.val := by
  have h := c22ActualPositiveEntry_crt q 1 1
  simp only [c22ActualSiteResidue_val] at h
  change q.val ^ (1 : ℕ) = (-1 : ℂ) ^ (1 : ℕ) * c22ActualCRTPrimeRoot q ^ (1 : ℕ) at h
  simpa only [pow_one, neg_one_mul] using h.symm

theorem split_to_original (q : C22ProjectiveRoot) (U V : Shore) :
    labelled (p := 11) (-c22ActualCRTPrimeRoot q) U V = c22OrderedFourierMinor q U V := by
  rw [root_negative]
  apply Matrix.ext
  intro i j
  exact (c22OrderedFourierMinor_entry q U V i j).symm

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
