module

public import Cyc22DigitsLabelCentralFlatJetDuoOther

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

/-- Mean of the three remaining entries after one deletion from a quartet. -/
abbrev omitMean (W : Keys) (a : F) := 4*((∑ x ∈ W, x)-a)
/-- Set of means obtained by deleting each of four entries. -/
abbrev fourMeans (W : Keys) := W.image (omitMean W)

variable {W : Keys} {a : F}

/-- Deleting a different original omitted position changes
the mean. There is no division by a position. -/
theorem omit_inj (W : Keys) : Function.Injective (omitMean W) := by
  intro x z he
  have e := mul_left_cancel₀ (by decide : (4 : F) ≠ 0) he
  have h := congrArg (fun d : F => (∑ a ∈ W, a)-d) e
  simpa only [sub_sub_cancel] using h

theorem means_size (hW : W.card = 4) : (fourMeans W).card = 4 :=
  (Finset.card_image_of_injective W (omit_inj W)).trans hW

theorem drop_mean (ha : a ∈ W) (ht : Clean t) (he : Sites t = W.erase a) :
    mean t = omitMean W a := by
  have hsum : (∑ x ∈ W.erase a, x) + a = ∑ x ∈ W, x :=
    Finset.sum_erase_add W (fun x => x) ha
  rw [← he,three_sum ht] at hsum
  rw [omitMean,← hsum,add_sub_cancel_right,mean,total,add_assoc]

theorem four_omissions (ht : Clean t) (w : DuoAt q y t u v h k N A B)
    (ha : a ∈ (Sites t)ᶜ) (hz : A a = 0) :
    (insert a (Sites t)).card = 4 ∧ Within (insert a (Sites t))ᶜ A := by
  constructor
  · rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp ha),three_keys ht]
  intro r hr
  exact Finset.mem_compl.mpr fun e => (Finset.mem_insert.mp e).elim
    (fun f => hr (f.symm ▸ hz)) (Finset.mem_compl.mp (w.left r hr))

/-- The same A and B work at each of the four means
4(S−a), computed from the same four-set with sum S. -/
theorem every_drop (hW : W.card = 4) (hw : Within Wᶜ A)
    (w : DuoAt q y t u v h k N A B) {d : F} (hd : d ∈ fourMeans W) :
    ∃ t', Clean t' ∧ mean t' = d ∧ DuoAt q y t' u v h k N A B := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
  have he : (W.erase r).card = 3 := by rw [Finset.card_erase_of_mem hr,hW]
  obtain ⟨t',ht',et⟩ := pack_three he
  refine ⟨t',ht',drop_mean hr ht' et,?_,w.right,w.plus,w.minus,w.nontrivial⟩
  rw [et]
  intro x hx
  exact Finset.mem_compl.mpr fun hm =>
    Finset.mem_compl.mp (hw x hx) (Finset.mem_erase.mp hm).2

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
