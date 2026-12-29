module

public import Cyc22TwelvePairReflect
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex

/-- Row sites constructed from the primary keys and the paired keys. -/
@[expose] def rows (a : Row) : Shore :=
  material (fun e => if e = a.1 then primary a.2.val else a.2.val)

theorem main_rows (a : Row) : keys (rows a) a.1 = primary a.2.val := by
  rw [rows,slices,ite_eq_left rfl]

theorem small_rows (a : Row) : keys (rows a) (opp a.1) = a.2.val := by
  rw [rows,slices,ite_eq_right (opp_ne _)]

theorem parity_total (U : Shore) (e : Fin 2) :
    (keys U e).card + (keys U (opp e)).card = U.card := by
  rcases bits e with rfl | rfl
  · exact key_total U
  · rw [add_comm]
    exact key_total U

theorem build_rows (a : Row) :
    ∃ r : RowFrame (rows a), r.omissions = agree := by
  have h7 : (keys (rows a) a.1).card = 7 := by rw [main_rows, primary_size]
  have h9 : (rows a).card = 9 := by
    rw [← parity_total _ a.1,h7,small_rows,pair_size]
  obtain ⟨t,y,ht,he⟩ := Finset.card_eq_two.mp (pair_size a.2)
  have hw : y-t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hm : a.2.val = {t,t+(y-t)} := by rw [show t+(y-t) = y by ring,he]
  let r : RowFrame (rows a) :=
    ⟨a.1,t,y-t,hw,h9,h7,(small_rows a).trans hm⟩
  refine ⟨r,?_⟩
  change ((keys (rows a) a.1).image (pull t (y-t)))ᶜ = agree
  rw [main_rows,hm,primary_image hw,compl_compl]

theorem row_inverse {U : Shore} (r : RowFrame U) (hr : r.omissions = agree) :
    ∃ a : Row, rows a = U := by
  have hc : (keys U (opp r.e)).card = 2 := by
    have h := parity_total U r.e
    rw [r.major,r.size] at h
    omega
  let s : Pairs := ⟨keys U (opp r.e),Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,hc⟩⟩
  let a : Row := (r.e,s)
  refine ⟨a,by_keys ?_⟩
  intro e
  rcases fork e r.e with rfl | rfl
  · exact (main_rows a).trans (from_agreement r hr)
  · exact small_rows a

theorem rows_injective : Function.Injective rows := by
  rintro ⟨e,s⟩ ⟨f,t⟩ he
  have eq : f = e := by
    have h7 : (keys (rows (f,t)) f).card = 7 := by
      exact (congrArg Finset.card (main_rows (f,t))).trans (primary_size t)
    by_contra hne
    have hh : keys (rows (e,s)) f = s.val := by rw [rows,slices,ite_eq_right hne]
    rw [← he,hh,pair_size] at h7
    omega
  subst f
  have hk := (small_rows (e,s)).symm.trans
    ((congrArg (fun U => keys U (opp e)) he).trans (small_rows (e,t)))
  exact congrArg (fun x : Pairs => (e,x)) (Subtype.ext hk)

theorem row_doubles {U : Shore} (r : RowFrame U) (hr : r.omissions = agree) :
    doubles U = 2 := by
  have ha : keys U (opp r.e) ⊆ keys U r.e := by
    rw [← from_agreement r hr,r.pair]
    have ht : r.t ≠ r.t+r.w := fun h =>
      r.unit (add_left_cancel (h.symm.trans (add_zero r.t).symm))
    intro x hx
    rw [primary_pair ht,add_sub_cancel_left]
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h,show pull r.t r.w r.t = 0 by simp [pull]]
      exact agree_no_zero
    · rw [Finset.mem_singleton.mp h,
        show r.t+r.w = push r.t r.w 1 by simp [push],pull_push r.unit]
      exact agree_no_one
  have hi : keys U 0 ∩ keys U 1 = keys U (opp r.e) := by
    ext x
    rw [Finset.mem_inter]
    rcases bits r.e with e | e <;> rw [e] at ha ⊢
    · exact ⟨fun h => h.2,fun h => ⟨ha h,h⟩⟩
    · exact ⟨fun h => h.1,fun h => ⟨h,ha h⟩⟩
  rw [← key_inter,hi]
  have h := parity_total U r.e
  rw [r.major,r.size] at h
  omega

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
