module

public import Cyc22TwelveMatrix
public import Cyc22TwelveColumnLaws
import Mathlib.Data.Fintype.BigOperators

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace RowFrame
variable {U V : Shore} (r : RowFrame U) (c : ColumnFrame V)

theorem sum_major (q : C22ProjectiveRoot) (d : r.Index → ℂ)
    (f : K → ℂ) (hf : ∀ x ∈ r.omissions, f x = 0)
    (hm : ∀ i : ↥r.majorSites, d (.inl i) = f i.val) (v : K) :
    (∑ i : ↥r.majorSites, d (.inl i) * phase q (i.val * v)) = signal q f v := by
  calc
    _ = ∑ x ∈ r.majorSites, f x * phase q (x*v) := by
      rw [Finset.sum_subtype r.majorSites (p := fun x => x ∈ r.majorSites) (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hm]
    _ = _ := by
      unfold signal
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [hf x (Finset.mem_compl.mpr hx), zero_mul]

theorem dot_iff (q : C22ProjectiveRoot) (d : r.Index → ℂ)
    (f : K → ℂ) (a b : ℂ) (hf : ∀ x ∈ r.omissions, f x = 0)
    (hm : ∀ i : ↥r.majorSites, d (.inl i) = f i.val)
    (ha : d (.inr false) = -a) (hb : d (.inr true) = -b) (j : ↥V) :
    (∑ i, d i * r.reduced c q i j) = 0 ↔
      signal q f (c.v r.w j) = bit (parity j.val) * (a+b*phase q (c.v r.w j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  change (∑ i : ↥r.majorSites, d (.inl i) * phase q (i.val * c.v r.w j)) +
     (d (.inr true) * (bit (parity j.val) * phase q (c.v r.w j)) +
      d (.inr false) * (bit (parity j.val) * 1)) = 0 ↔ _
  rw [r.sum_major q d f hf hm, ha, hb]
  have hs : -b * (bit (parity j.val) * phase q (c.v r.w j)) +
      -a * (bit (parity j.val) * 1) =
      -(bit (parity j.val) * (a+b*phase q (c.v r.w j))) := by ring
  rw [hs, ← sub_eq_add_neg, sub_eq_zero]

theorem row_equations (q : C22ProjectiveRoot) :
    dropRows (r.reduced c q) ↔
    ∃ (f : K → ℂ) (a b : ℂ), (f ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) ∧
      (∀ x ∈ r.omissions, f x = 0) ∧
      ∀ j : ↥V, signal q f (c.v r.w j) =
        bit (parity j.val) * (a + b * phase q (c.v r.w j)) := by
  constructor
  · rintro ⟨d,⟨i,hi⟩,hd⟩
    let f : K → ℂ := fun x => if h : x ∈ r.majorSites then d (.inl ⟨x,h⟩) else 0
    have hf : ∀ x ∈ r.omissions, f x = 0 := by
      intro x hx
      exact dite_eq_right (Finset.mem_compl.mp hx)
    have hm : ∀ i : ↥r.majorSites, d (.inl i) = f i.val := by
      intro i
      simp [f,i.property]
    refine ⟨f,-d (.inr false),-d (.inr true),?_,hf,fun j => ?_⟩
    · cases i with
      | inl i =>
        left
        intro h
        exact hi ((hm i).trans (congrFun h i.val))
      | inr i =>
        cases i
        · exact Or.inr (Or.inl (neg_ne_zero.mpr hi))
        · exact Or.inr (Or.inr (neg_ne_zero.mpr hi))
    · exact (r.dot_iff c q d f (-d (.inr false)) (-d (.inr true)) hf hm
        (by simp) (by simp) j).mp (hd j)
  · rintro ⟨f,a,b,hn,hf,he⟩
    let d : r.Index → ℂ := Sum.elim (fun x => f x.val) (fun i => if i then -b else -a)
    refine ⟨d,?_,fun j => (r.dot_iff c q d f a b hf (fun _ => rfl) rfl rfl j).mpr (he j)⟩
    rcases hn with h | h | h
    · by_contra hzero
      apply h
      funext x
      by_cases hx : x ∈ r.majorSites
      · exact not_not.mp (fun hne => hzero ⟨.inl ⟨x,hx⟩,hne⟩)
      · exact hf x (Finset.mem_compl.mpr hx)
    · exact ⟨.inr false,neg_ne_zero.mpr h⟩
    · exact ⟨.inr true,neg_ne_zero.mpr h⟩

end RowFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
