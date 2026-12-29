module

import RFC2pNewtonBlocks
public import RFT41C14Erasure
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Filter

public section

/- Exact order-14 sorted rectangular rank selector. No choices of actual masks or root values.
-/
noncomputable section
namespace RF.T41.Fourteen.Newton
open RF.T41.Cyclic

/-- Subset of the cyclic group of order fourteen. -/
abbrev Shore := Finset (ZMod 14)

/-- Part of the mask having the specified parity. -/
@[expose] def layer (U : Shore) (e : Bool) : Shore := U.filter fun i => bit i = e
/-- Number of labels in the chosen parity layer. -/
@[expose] def width (U : Shore) (e : Bool) : ℕ := (layer U e).card

theorem opp : ∀ e : Bool, (!e) ≠ e := by decide

theorem width_cap (U : Shore) (e : Bool) : width U e ≤ 7 := by
  let g := fun i : ↥(layer U e) => key i.val
  have hg : Function.Injective g := by
    intro i j h
    have hi : bit i.val = e := (Finset.mem_filter.mp i.property).2
    have hj : bit j.val = e := (Finset.mem_filter.mp j.property).2
    exact Subtype.ext (crt_ext _ _ (hi.trans hj.symm) h)
  have h := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, show Fintype.card I = 7 by decide] at h
  exact h

theorem width_sum (U : Shore) (e : Bool) : width U e + width U (!e) = U.card := by
  have d : Disjoint (layer U e) (layer U (!e)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i h k
    exact opp e ((Finset.mem_filter.mp k).2.symm.trans (Finset.mem_filter.mp h).2)
  have c : layer U e ∪ layer U (!e) = U := by
    ext i
    rw [Finset.mem_union]
    simp only [layer, Finset.mem_filter]
    cases e <;> cases h : bit i <;> simp
  unfold width
  rw [← Finset.card_union_of_disjoint d, c]

/-- Selection lives in the given shore, not just in ZMod 7.
Take the first n slots of an abstract equivalence on its bit filter. -/
private theorem select_layer (U : Shore) (e : Bool) (n : ℕ) (hn : n ≤ width U e) :
    ∃ u : Fin n → ↥U, Function.Injective (fun i => (u i).val) ∧
      ∀ i, bit (u i).val = e := by
  let S := layer U e
  have h : n ≤ Fintype.card ↥S := by rw [Fintype.card_coe]; exact hn
  let slot : Fin n → Fin (Fintype.card ↥S) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  let pick := fun i : Fin n => (Fintype.equivFin ↥S).symm (slot i)
  have mem (i : Fin n) : (pick i).val ∈ U ∧ bit (pick i).val = e :=
    Finset.mem_filter.mp (pick i).property
  refine ⟨fun i => ⟨(pick i).val, (mem i).1⟩, ?_, fun i => (mem i).2⟩
  intro i j eq
  have he : pick i = pick j := Subtype.ext eq
  have hs : slot i = slot j := (Fintype.equivFin ↥S).symm.injective he
  have hv := congrArg Fin.val hs
  exact Fin.ext hv

private theorem select_both (U : Shore) (e : Bool) (r s : ℕ)
    (hr : r ≤ width U e) (hs : s ≤ width U (!e)) :
    ∃ u : (Fin r ⊕ Fin s) → ↥U, Function.Injective (fun i => (u i).val) ∧
      (∀ i : Fin r, bit (u (.inl i)).val = e) ∧
      (∀ j : Fin s, bit (u (.inr j)).val = !e) := by
  obtain ⟨x,hx,ex⟩ := select_layer U e r hr
  obtain ⟨y,hy,ey⟩ := select_layer U (!e) s hs
  refine ⟨Sum.elim x y, ?_, ex, ey⟩
  intro i j eq
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hx eq)
    | inr j =>
      have z : bit (x i).val = bit (y j).val := congrArg bit eq
      exact (opp e ((ey j).symm.trans (z.symm.trans (ex i)))).elim
  | inr i =>
    cases j with
    | inl j =>
      have z : bit (y i).val = bit (x j).val := congrArg bit eq
      exact (opp e ((ey i).symm.trans (z.trans (ex j)))).elim
    | inr j => exact congrArg Sum.inr (hy eq)

private def L (r s : ℕ) : Finset (Fin r ⊕ Fin s) :=
  Finset.univ.map (⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩ : Fin r ↪ (Fin r ⊕ Fin s))

private def R (r s : ℕ) : Finset (Fin r ⊕ Fin s) :=
  Finset.univ.map (⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩ : Fin s ↪ (Fin r ⊕ Fin s))

private theorem L_mem {r s : ℕ} (i : Fin r ⊕ Fin s) :
    i ∈ L r s ↔ ∃ j : Fin r, Sum.inl j = i := by
  simp only [L, Finset.mem_map, Finset.mem_univ, true_and]; rfl

private theorem R_mem {r s : ℕ} (i : Fin r ⊕ Fin s) :
    i ∈ R r s ↔ ∃ j : Fin s, Sum.inr j = i := by
  simp only [R, Finset.mem_map, Finset.mem_univ, true_and]; rfl

private theorem L_card (r s : ℕ) : (L r s).card = r := by
  rw [L, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem R_card (r s : ℕ) : (R r s).card = s := by
  rw [R, Finset.card_map, Finset.card_univ, Fintype.card_fin]

open Legendre.Kary.Signed.C2pNewton renaming degree → position

/-- No residue-rank premise: construct every SortedLists field, including
the two independent assignments and all ordinals of the original lists. -/
theorem list_bound {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (U V : Shore) (e f : Bool) (r s : ℕ) (hsr : s ≤ r)
    (hrU : r ≤ width U e) (hrV : r ≤ width V f)
    (hsU : s ≤ width U (!e)) (hsV : s ≤ width V (!f)) :
    r + s ≤ (physical q U V).rank := by
  obtain ⟨u,hu,uL,uR⟩ := select_both U e r s hrU hsU
  obtain ⟨v,hv,vL,vR⟩ := select_both V f r s hrV hsV
  have lists : SortedLists (fun i => (u i).val) (fun i => (v i).val)
      position (L r s) (R r s) e f := by
    refine ⟨hu,hv,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      obtain ⟨j,rfl⟩ := (L_mem i).mp hi
      obtain ⟨l,hl⟩ := (R_mem _).mp hj
      cases hl
    · ext i
      rw [Finset.mem_union, L_mem, R_mem]
      cases i <;> simp
    · rw [R_card, L_card]; exact hsr
    · rw [L_card]; exact hrU.trans (width_cap U e)
    · intro i hi
      obtain ⟨j,rfl⟩ := (L_mem i).mp hi
      exact vL j
    · intro i hi
      obtain ⟨j,rfl⟩ := (R_mem i).mp hi
      exact vR j
    · intro j hj
      rw [L_card] at hj
      exact ⟨Sum.inl ⟨j,hj⟩, uL _, rfl⟩
    · intro j hj
      rw [R_card] at hj
      exact ⟨Sum.inr ⟨j,hj⟩, uR _, rfl⟩
    · intro i
      cases i with
      | inl j =>
        rw [ite_eq_left (uL j), L_card]
        exact j.isLt
      | inr j =>
        have ne : bit (u (.inr j)).val ≠ e := by rw [uR j]; exact opp e
        rw [ite_eq_right ne, R_card]
        exact j.isLt
  have pick := selected_bound hq U V u v lists
  rw [L_card, R_card] at pick
  exact pick

/-- Either matching of the two bits. Exchange both lists only when
the second selected width is strictly larger. Ties take the first branch. -/
theorem paired_bound {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (U V : Shore) (e f : Bool) :
    min (width U e) (width V f) + min (width U (!e)) (width V (!f)) ≤
      (physical q U V).rank := by
  let r := min (width U e) (width V f)
  let s := min (width U (!e)) (width V (!f))
  change r+s ≤ _
  have rU : r ≤ width U e := min_le_left _ _
  have rV : r ≤ width V f := min_le_right _ _
  have sU : s ≤ width U (!e) := min_le_left _ _
  have sV : s ≤ width V (!f) := min_le_right _ _
  by_cases hs : s ≤ r
  · exact list_bound hq U V e f r s hs rU rV sU sV
  · rw [Nat.add_comm]
    have inv : ∀ u : Bool, (!(!u)) = u := by decide
    exact list_bound hq U V (!e) (!f) s r (by omega) sU sV
      (by rw [inv]; exact rU) (by rw [inv]; exact rV)

/-- Larger of the two parity-layer sizes. -/
@[expose] def large (U : Shore) : ℕ := max (width U false) (width U true)
/-- Smaller of the two parity-layer sizes. -/
@[expose] def small (U : Shore) : ℕ := min (width U false) (width U true)

private theorem orient (U : Shore) :
    ∃ e : Bool, width U e = large U ∧ width U (!e) = small U := by
  unfold large small
  by_cases h : width U true ≤ width U false
  · exact ⟨false, (max_eq_left h).symm, (min_eq_right h).symm⟩
  · have h' : width U false ≤ width U true := by omega
    exact ⟨true, (max_eq_right h').symm, (min_eq_left h').symm⟩

theorem sorted_rank {q : ℂ} (hq : IsPrimitiveRoot q 14) (U V : Shore) :
    min (large U) (large V) + min (small U) (small V) ≤ (physical q U V).rank := by
  obtain ⟨e,he,he'⟩ := orient U
  obtain ⟨f,hf,hf'⟩ := orient V
  have h := paired_bound hq U V e f
  rwa [he, he', hf, hf'] at h

/-- One-layer prime-minor lower bound without a scalar Fourier hypothesis. -/
theorem one_layer_rank {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (U V : Shore) (e f : Bool) (hU : width U e = U.card)
    (hV : U.card ≤ width V f) : U.card ≤ (physical q U V).rank := by
  have h := paired_bound hq U V e f
  rw [hU, min_eq_left hV] at h
  omega

end RF.T41.Fourteen.Newton
