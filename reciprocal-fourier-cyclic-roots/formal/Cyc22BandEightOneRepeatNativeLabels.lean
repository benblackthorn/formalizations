module

public import Cyc22BandEightOneRepeatPhysicalMean

import Mathlib.Data.Finset.Sort

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
open AdjFold.Twelve (opp)
open ZeroRepeat (integralAddress omittedCols)

noncomputable section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat
  renaming integralAddress_injective → integralAddress_inj

private def addressEquiv (S : Finset K) : ↥S ≃ ↥(S.image integralAddress) := by
  classical
  let f : ↥S → ↥(S.image integralAddress) :=
    fun x => ⟨integralAddress x.val,Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    have he := congrArg Subtype.val eq
    exact Subtype.ext (integralAddress_inj he)
  · intro y
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext ex⟩

private theorem address_card (S : Finset K) {k : ℕ} (h : S.card = k) :
    (S.image integralAddress).card = k := by
  rw [Finset.card_image_of_injective _ integralAddress_inj,h]

/-- Sort the actual canonical residue representatives, not the physical
parity tags and not a transported set of keys. -/
def ascendingKeys (S : Finset K) {k : ℕ} (h : S.card = k) : Fin k ≃ ↥S :=
  ((S.image integralAddress).orderIsoOfFin (address_card S h)).toEquiv.trans
    (addressEquiv S).symm

private theorem ordered_pair (S : Finset K) (hc : S.card = 2) :
    let e := ascendingKeys S hc
    S = {(e 0).val,(e 1).val} ∧ (e 0).val ≠ (e 1).val := by
  let e := ascendingKeys S hc
  refine ⟨?_,fun eq => (by decide : (0 : Fin 2) ≠ 1) (e.injective (Subtype.ext eq))⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have he : (e i).val = x := congrArg Subtype.val hi
    rw [← he]
    fin_cases i <;> simp [e]
  · intro hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; exact (e 0).property
    · rw [Finset.mem_singleton.mp hx]; exact (e 1).property

private theorem layer_size (S : Shore) (e : Fin 2) (n : ℕ)
    (total : S.card = 8) (large : (keys S e).card = n) :
    (keys S (opp e)).card = 8-n := by
  have tot : (keys S 0).card + (keys S 1).card = S.card := by rw [key_total]
  rcases (show e = 0 ∨ e = 1 from (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) e) with rfl|rfl
  · rw [show opp (0 : Fin 2) = 1 by decide]
    omega
  · rw [show opp (1 : Fin 2) = 0 by decide]
    omega

private theorem complement_keys_sum (X : Finset K) (z : Fin 5 ≃ ↥(Xᶜ)) :
    (∑ i,(z i).val) = -(∑ x ∈ X,x) := by
  rw [Fintype.sum_equiv z (fun i => (z i).val) (fun j => j.val) (fun _ => rfl),
    Finset.sum_coe_sort Xᶜ (fun x => x)]
  apply eq_neg_iff_add_eq_zero.mpr
  rw [Finset.sum_compl_add_sum]
  decide

/-- One canonical set of ordered keys, shared by the linear and quadratic
receivers. All coordinates are the original residues; ordering uses Fin 11. -/
structure NativeLabels (U V : Shore) (α β : Fin 2) (h : K) where
  /-- Enumeration of the five missing major row residues. -/
  z : Fin 5 ≃ ↥((keys U α)ᶜ)
  /-- Enumeration of the four column residues omitted by both parities. -/
  a : Fin 4 ≃ ↥(omittedCols (keys V β) (keys V (opp β)))
  /-- Enumeration of the two minor row keys. -/
  y : Fin 2 ≃ ↥(keys U (opp α))
  /-- Ordering of the two minor column keys other than the repeated one. -/
  e : Fin 2 ≃ ↥((keys V (opp β)).erase h)
  short : keys U (opp α) = {(y 0).val,(y 1).val}
  distinctY : (y 0).val ≠ (y 1).val
  exclusive : (keys V (opp β)).erase h = {(e 0).val,(e 1).val}
  distinctE : (e 0).val ≠ (e 1).val
  avoid : ∀ i j,(a i).val ≠ (e j).val
  notShared : ∀ j,(e j).val ≠ h
  complementSum : (∑ i,(z i).val) = -(∑ x ∈ keys U α,x)

/-- Original residue labels recovered from both parity layers. -/
def nativeLabels (U V : Shore) (α β : Fin 2)
    (widthU : U.card = 8) (widthV : V.card = 8)
    (majorU : (keys U α).card = 6) (majorV : (keys V β).card = 5)
    (h : K) (shared : keys V β ∩ keys V (opp β) = {h}) :
    NativeLabels U V α β h := by
  classical
  let X := keys U α
  let Y := keys U (opp α)
  let C₀ := keys V β
  let N := keys V (opp β)
  let H := omittedCols C₀ N
  have cardY : Y.card = 2 := by simpa [Y] using layer_size U α 6 widthU majorU
  have cardN : N.card = 3 := by simpa [N] using layer_size V β 5 widthV majorV
  have inN : h ∈ N := (Finset.mem_inter.mp (show h ∈ C₀ ∩ N by rw [shared]; simp)).2
  have cardE : (N.erase h).card = 2 := by rw [Finset.card_erase_of_mem inN,cardN]
  have cardZ : (Xᶜ).card = 5 := by
    rw [Finset.card_compl]
    rw [show X.card = 6 from majorU]
    decide
  have cardH : H.card = 4 := by
    have k := Finset.card_union_add_card_inter C₀ N
    change C₀.card = 5 at majorV
    rw [show C₀ ∩ N = {h} from shared,Finset.card_singleton,majorV,cardN] at k
    have c : (C₀ ∪ N).card = 7 := by omega
    change ((C₀ ∪ N)ᶜ).card = 4
    rw [Finset.card_compl,c]
    decide
  let z := ascendingKeys Xᶜ cardZ
  let a := ascendingKeys H cardH
  let y := ascendingKeys Y cardY
  let e := ascendingKeys (N.erase h) cardE
  obtain ⟨hs,lr⟩ := ordered_pair Y cardY
  obtain ⟨he,ne⟩ := ordered_pair (N.erase h) cardE
  have avoid (i : Fin 4) (j : Fin 2) : (a i).val ≠ (e j).val := by
    intro eq
    have ha : (a i).val ∉ C₀ ∧ (a i).val ∉ N := by
      simpa only [H,omittedCols,Finset.mem_compl,Finset.mem_union,not_or] using (a i).property
    exact ha.2 (eq.symm ▸ Finset.mem_of_mem_erase (e j).property)
  have neH (j : Fin 2) : (e j).val ≠ h := (Finset.mem_erase.mp (e j).property).1
  exact ⟨z,a,y,e,hs,lr,he,ne,avoid,neH,complement_keys_sum X z⟩

/-- The physical vanishing and coefficient reader use the same literal
ascending orders and exclusive pair; no second choice of ordering. -/
theorem NativeLabels.positive_W_low
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) {d : ℕ} (hd : d < 16) :
    (oneRepeatExpMainTermW (fun i => (L.z i).val) (fun i => (L.a i).val)
      (L.y 0).val (L.y 1).val h (L.e 0).val +
    oneRepeatExpMainTermW (fun i => (L.z i).val) (fun i => (L.a i).val)
      (L.y 0).val (L.y 1).val h (L.e 1).val).coeff d = 0 := by
  have hnot : (L.e 0).val ∉ ({(L.e 1).val} : Finset K) := by
    simpa only [Finset.mem_singleton] using L.distinctE
  simpa only [L.exclusive,Finset.sum_insert hnot,Finset.sum_singleton] using
    positive_W_main_low q positive α β h (L.y 0).val (L.y 1).val
      L.distinctY L.short shared L.z L.a hd

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
