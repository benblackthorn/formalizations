module

public import Cyc22DigitsLabelCentralFlatProjective
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign sign_ne sign_neg alternatives)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {x y z k : F}

/-- Left mark at y compared with a nonzero direction k. -/
@[expose] def markSites (y k : F) : Keys := by
  classical
  exact Finset.univ.filter fun x => hit x y = sign k

theorem mark_mem : x ∈ markSites y k ↔ hit x y = sign k := by
  classical
  simp only [markSites,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mark_size (y : F) (hk : k ≠ 0) : (markSites y k).card = 5 := by
  refine Eq.trans (Finset.card_bij' (fun x _ => (y-x)/k) (fun r _ => y-r*k)
    (fun _ hx => (mark_ratio hk).mp (mark_mem.mp hx)) ?_ ?_ ?_) (colour_size true)
  · intro r hr
    apply mark_mem.mpr
    apply (mark_ratio hk).mpr
    rw [sub_sub_cancel,mul_div_cancel_right₀ _ hk]
    exact hr
  · intro x _
    rw [div_mul_cancel₀ _ hk,sub_sub_cancel]
  · intro r _
    rw [sub_sub_cancel,mul_div_cancel_right₀ _ hk]

theorem mark_choice (hk : k ≠ 0) (hx : y ≠ x) :
    x ∈ markSites y k ∨ x ∈ markSites y (-k) := by
  rw [mark_mem,mark_mem,hit,C22Digits.Center.tone,sign_neg]
  rcases alternatives hk with h|h <;>
    rcases alternatives (sub_ne_zero.mpr hx) with ht|ht <;> simp [h,ht]

theorem marks_disjoint (y : F) (hk : k ≠ 0) :
    Disjoint (markSites y k) (markSites y (-k)) := by
  refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
  have h := (mark_mem.mp h₁).symm.trans (mark_mem.mp h₂)
  rw [sign_neg] at h
  have ht : (2 : ℂ)*sign k = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h
  exact mul_ne_zero two_ne_zero (sign_ne hk) ht

theorem reflect_mark (hx : x ∈ diagonalSites y z ∩ markSites y k) :
    y+z-x ∈ diagonalSites y z ∩ markSites y (-k) := by
  obtain ⟨hd,hm⟩ := Finset.mem_inter.mp hx
  have h := diag_mem.mp hd
  unfold diagonal hit C22Digits.Center.tone at h
  rw [Finset.mem_inter,diag_mem,mark_mem,diagonal,hit,C22Digits.Center.tone,C22Digits.Center.tone,
    show y-(y+z-x) = -(z-x) by ring,show z-(y+z-x) = -(y-x) by ring,
    sign_neg,sign_neg,sign_neg,← h]
  exact ⟨rfl,congrArg Neg.neg (mark_mem.mp hm)⟩

/-- Four diagonal keys split equally by reflection; y,z are
excluded before the two nonzero signs are used. -/
theorem halves (hyz : y ≠ z) (hk : k ≠ 0) :
    (diagonalSites y z ∩ markSites y k).card = 2 := by
  let S := diagonalSites y z
  let A := S ∩ markSites y k
  let B := S ∩ markSites y (-k)
  have hu : A ∪ B = S := by
    ext x
    unfold A B
    rw [Finset.mem_union,Finset.mem_inter,Finset.mem_inter]
    refine ⟨fun h => h.elim And.left And.left,fun hx => ?_⟩
    rcases mark_choice hk (diag_avoids hyz (diag_mem.mp hx)).1 with hp|hn
    · exact .inl ⟨hx,hp⟩
    · exact .inr ⟨hx,hn⟩
  have hd : Disjoint A B :=
    (marks_disjoint y hk).mono Finset.inter_subset_right Finset.inter_subset_right
  have he : A.card = B.card := by
    refine Finset.card_bij' (fun x _ => y+z-x) (fun x _ => y+z-x)
      (fun _ hx => reflect_mark hx) ?_ ?_ ?_
    · intro x hx
      simpa only [neg_neg] using reflect_mark (k := -k) (y := y) (z := z) hx
    · intro x _
      rw [sub_sub_cancel]
    · intro x _
      rw [sub_sub_cancel]
  have ht := (Finset.card_union_of_disjoint hd).symm.trans
    ((congrArg Finset.card hu).trans (diagonal_size hyz))
  change A.card = 2
  omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
