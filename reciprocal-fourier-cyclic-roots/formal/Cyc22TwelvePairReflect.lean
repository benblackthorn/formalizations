module

public import Cyc22TwelvePairIndex
public import Cyc22TwelveAgree
public import Cyc22TwelveRowFrame

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex

/-- No order on the pair is part of the code. -/
@[expose] def primary (M : Finset K) : Finset K := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ t ∈ M, ∃ y ∈ M, t ≠ y ∧ pull t (y-t) x ∉ agree

theorem flip_pull {t y : K} (ht : t ≠ y) (x : K) :
    pull y (t-y) x = 1 - pull t (y-t) x := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h1 := sub_ne_zero.mpr ht
  have h2 := sub_ne_zero.mpr ht.symm
  unfold pull
  field_simp
  ring

theorem primary_pair {t y : K} (ht : t ≠ y) (x : K) :
    x ∈ primary {t,y} ↔ pull t (y-t) x ∉ agree := by
  classical
  rw [primary,Finset.mem_filter]
  constructor
  · rintro ⟨_,a,ha,b,hb,hab,h⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact h
    · rwa [flip_pull ht,agree_flip] at h
    · exact (hab rfl).elim
  · intro h
    exact ⟨Finset.mem_univ _,t,by simp,y,by simp,ht,h⟩

theorem primary_image {t w : K} (hw : w ≠ 0) :
    (primary {t,t+w}).image (pull t w) = agreeᶜ := by
  have htw : t ≠ t+w := by
    intro h
    exact hw (add_left_cancel (h.symm.trans (add_zero t).symm))
  ext x
  rw [Finset.mem_image,Finset.mem_compl]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [primary_pair htw, add_sub_cancel_left] at ha
    exact ha
  · intro hx
    refine ⟨push t w x,?_,pull_push hw t x⟩
    rw [primary_pair htw,add_sub_cancel_left,pull_push hw]
    exact hx

theorem primary_size (s : Pairs) : (primary s.val).card = 7 := by
  obtain ⟨t,y,ht,he⟩ := Finset.card_eq_two.mp (pair_size s)
  have h := primary_image (t:=t) (sub_ne_zero.mpr ht.symm)
  rw [show t + (y-t) = y by ring] at h
  rw [he,← Finset.card_image_of_injective _ (pull_inj (sub_ne_zero.mpr ht.symm) t),
    h,Finset.card_compl,agree_size,show Fintype.card K = 11 by simp [K,ZMod.card]]

theorem from_agreement {U : Shore} (r : RowFrame U) (hr : r.omissions = agree) :
    primary (keys U (opp r.e)) = keys U r.e := by
  have him : (keys U r.e).image (pull r.t r.w) = agreeᶜ := by
    change r.majorSites = _
    rw [← hr,RowFrame.omissions,compl_compl]
  rw [r.pair]
  have h := (primary_image (t:=r.t) r.unit).trans him.symm
  ext x
  have hh := congrArg (fun T : Finset K => pull r.t r.w x ∈ T) h
  simpa [Finset.mem_image,(pull_inj r.unit r.t).eq_iff,eq_iff_iff] using hh

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
