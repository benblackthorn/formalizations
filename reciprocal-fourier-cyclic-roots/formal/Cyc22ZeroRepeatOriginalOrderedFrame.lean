module

public import Cyc22ZeroRepeatActualThreePairGrades
public import Cyc22ZeroRepeatFrameMoments
public import Cyc22BandEightZeroRepeatMatrix
import Mathlib.Logic.Equiv.Fin.Basic

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open scoped BigOperators
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
open BandEight.ConstantRows (OmittedFive OppositeFrame omittedCenter level)
open BandEight.ZeroRepeat (omittedCols)
open AdjFold.Twelve (opp)

private def keepSlot (p : Fin 3) : Fin 2 → Fin 3 :=
  (![![0,1], ![0,2], ![1,2]] : Fin 3 → Fin 2 → Fin 3) p

/-- Index of the omitted slot for each of the three pairs. -/
@[expose] def omitSlot (p : Fin 3) : Fin 3 := (![2,1,0] : Fin 3 → Fin 3) p

private theorem keep_injective (p : Fin 3) : Function.Injective (keepSlot p) := by
  revert p
  decide

private theorem keep_not_omit (p : Fin 3) (j : Fin 2) : keepSlot p j ≠ omitSlot p := by
  revert p j
  decide

private theorem keep_covers (p k : Fin 3) (hk : k ≠ omitSlot p) :
    ∃ j : Fin 2, keepSlot p j = k := by
  revert p k
  decide

theorem read_omitted {N : Finset K} (n : Fin 3 ≃ ↥N) (p : Fin 3) :
    pairOmit (fun j => (n j).val) p = (n (omitSlot p)).val := by
  fin_cases p <;> rfl

private def listOnSum {C N : Finset K} (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥(omittedCols C N)) (n : Fin 3 ≃ ↥N) (p : Fin 3) :
    Fin 3 ⊕ Fin 2 → ↥(Cᶜ.erase (n (omitSlot p)).val) :=
  fun x => match x with
  | .inl i =>
      ⟨(h i).val, by
        have hh : (h i).val ∉ C ∪ N := Finset.mem_compl.mp (h i).property
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_compl.mpr ?_⟩
        · intro e
          exact hh (Finset.mem_union.mpr (Or.inr (e.symm ▸ (n (omitSlot p)).property)))
        · exact fun e => hh (Finset.mem_union.mpr (Or.inl e))⟩
  | .inr j =>
      ⟨(n (keepSlot p j)).val, Finset.mem_erase.mpr
        ⟨fun e => keep_not_omit p j (n.injective (Subtype.ext e)),
         Finset.mem_compl.mpr
           (fun hc => Finset.disjoint_left.mp sep hc (n (keepSlot p j)).property)⟩⟩

private theorem listOnSum_bijective {C N : Finset K} (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥(omittedCols C N)) (n : Fin 3 ≃ ↥N) (p : Fin 3) :
    Function.Bijective (listOnSum sep h n p) := by
  constructor
  · rintro (i | i) (j | j) eq
    · have e := congrArg Subtype.val eq
      exact congrArg Sum.inl (h.injective (Subtype.ext e))
    · have hh : (h i).val ∉ C ∪ N := Finset.mem_compl.mp (h i).property
      have e : (h i).val = (n (keepSlot p j)).val := congrArg Subtype.val eq
      exact (hh (Finset.mem_union.mpr (Or.inr (e.symm ▸ (n (keepSlot p j)).property)))).elim
    · have hh : (h j).val ∉ C ∪ N := Finset.mem_compl.mp (h j).property
      have e : (h j).val = (n (keepSlot p i)).val := (congrArg Subtype.val eq).symm
      exact (hh (Finset.mem_union.mpr (Or.inr (e.symm ▸ (n (keepSlot p i)).property)))).elim
    · have e := congrArg Subtype.val eq
      exact congrArg Sum.inr (keep_injective p (n.injective (Subtype.ext e)))
  · intro x
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp x.property
    have hc := Finset.mem_compl.mp hx
    by_cases hn : x.val ∈ N
    · obtain ⟨k,hk⟩ := n.surjective ⟨x.val,hn⟩
      have e : (n k).val = x.val := congrArg Subtype.val hk
      have nk : k ≠ omitSlot p := by
        intro bad
        rw [bad] at e
        exact hne e.symm
      obtain ⟨j,hj⟩ := keep_covers p k nk
      refine ⟨.inr j,Subtype.ext ?_⟩
      change (n (keepSlot p j)).val = x.val
      rw [hj,e]
    · have hm : x.val ∈ omittedCols C N := Finset.mem_compl.mpr (by
        intro hu
        exact (Finset.mem_union.mp hu).elim hc hn)
      obtain ⟨j,hj⟩ := h.surjective ⟨x.val,hm⟩
      have e : (h j).val = x.val := congrArg Subtype.val hj
      exact ⟨.inl j,Subtype.ext e⟩

/-- Ordering of five complementary sites from the three omissions and the retained pair. -/
noncomputable def exactPairListing {C N : Finset K} (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥(omittedCols C N)) (n : Fin 3 ≃ ↥N) (p : Fin 3) :
    Fin 5 ≃ ↥(Cᶜ.erase (pairOmit (fun j => (n j).val) p)) :=
  (finSumFinEquiv (m := 3) (n := 2)).symm.trans
    ((Equiv.ofBijective (listOnSum sep h n p) (listOnSum_bijective sep h n p)).trans
      (Equiv.cast (congrArg (fun a : K => ↥(Cᶜ.erase a)) (read_omitted n p).symm)))

theorem exactPairListing_read {C N : Finset K} (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥(omittedCols C N)) (n : Fin 3 ≃ ↥N) (p : Fin 3) :
    (fun k => (exactPairListing sep h n p k).val) =
      pairedLongLabels (fun j => (h j).val)
        (pairLeft (fun j => (n j).val) p) (pairRight (fun j => (n j).val) p) := by
  funext k
  fin_cases p <;> fin_cases k <;> rfl

theorem listing_card {S : Finset K} (l : Fin 5 ≃ ↥S) : S.card = 5 := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr l).symm

/-- Use the original physical orders of Z, H and N unchanged. A generated
column listing consists of H in its given order, followed by the ordered
N pair; its image is exactly the original level complement minus the omitted key. -/
@[expose] noncomputable def originalOrderedThreeFrame {V : Shore} (w : OppositeFrame V)
    (epsSign : w.eps = 1 ∨ w.eps = -1) (Z : Finset K) (z : Fin 5 ≃ ↥Z)
    (h : Fin 3 ≃ ↥(omittedCols (keys V w.beta) (keys V (opp w.beta))))
    (n : Fin 3 ≃ ↥(keys V (opp w.beta)))
    (sep : Disjoint (keys V w.beta) (keys V (opp w.beta))) :
    OrderedThreeFrame (fun i => (z i).val) (fun j => (h j).val) (fun j => (n j).val)
      (omittedCenter Z) w.o w.eps := by
  let N := fun j : Fin 3 => (n j).val
  let S := fun p : Fin 3 => (level w.o w.eps)ᶜ.erase (pairOmit N p)
  have set_read (p : Fin 3) : ((keys V w.beta)ᶜ.erase (pairOmit N p)) = S p := by
    dsimp only [S]
    rw [w.major]
  let L (p : Fin 3) : Fin 5 ≃ ↥(S p) :=
    (exactPairListing sep h n p).trans
      (Equiv.cast (congrArg (fun T : Finset K => ↥T) (set_read p)))
  have L_read (p : Fin 3) :
      (fun k => (L p k).val) =
        pairedLongLabels (fun j => (h j).val) (pairLeft N p) (pairRight N p) := by
    have v := exactPairListing_read sep h n p
    funext k
    have cast_val {A B : Finset K} (e : A = B) (x : ↥A) :
        (Equiv.cast (congrArg (fun T : Finset K => ↥T) e) x).val = x.val := by
      cases e
      rfl
    exact (cast_val (set_read p) _).trans (congrFun v k)
  let r : OmittedFive Z := ⟨z⟩
  let c (p : Fin 3) : OmittedFive (S p) := ⟨L p⟩
  have hr : r.t = centeredKeys (fun i => (z i).val) (omittedCenter Z) := rfl
  have hc (p : Fin 3) : (c p).t =
      centeredKeys (pairedLongLabels (fun j => (h j).val) (pairLeft N p) (pairRight N p))
        (omittedCenter (S p)) := by
    funext k
    change (L p k).val - omittedCenter (S p) = _
    exact congrArg (fun x : K => x - omittedCenter (S p)) (congrFun (L_read p) k)
  refine ⟨Z,r,listing_card z,?_,hr,epsSign,?_,fun p => omittedCenter (S p),c,?_,hc⟩
  · rw [← hr]
    exact r.sum_zero (listing_card z)
  · intro p
    rw [← w.major,read_omitted n p]
    exact fun hC => Finset.disjoint_left.mp sep hC (n (omitSlot p)).property
  · intro p
    rw [← hc p]
    exact (c p).sum_zero (listing_card (L p))

theorem originalOrderedThreeFrame_rowSet {V : Shore} (w : OppositeFrame V)
    (epsSign : w.eps = 1 ∨ w.eps = -1) (Z : Finset K) (z : Fin 5 ≃ ↥Z)
    (h : Fin 3 ≃ ↥(omittedCols (keys V w.beta) (keys V (opp w.beta))))
    (n : Fin 3 ≃ ↥(keys V (opp w.beta)))
    (sep : Disjoint (keys V w.beta) (keys V (opp w.beta))) :
    (originalOrderedThreeFrame w epsSign Z z h n sep).rowSet = Z := rfl

end RF.CyclicRootRoles.At22.ZeroRepeat
