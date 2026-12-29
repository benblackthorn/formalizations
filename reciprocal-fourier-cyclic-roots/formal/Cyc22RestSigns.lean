module

import Cyc22CenteredMiddle
public import Cyc22RestFault
public import Cyc22CenteredStrictCut
public import Cyc22CapWave

/-! Both common signs are kept in the unbalanced window. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Equal split into five column keys of each parity. -/
@[expose] def Balanced (p : Masks) : Prop :=
  (keys p.2 0).card = 5 ∧ (keys p.2 1).card = 5

/-- Disjoint six and three row keys with two doubled keys among eight column residues. -/
structure Unequal (X Y C D : Keys) : Prop where
  big : X.card = 6
  small : Y.card = 3
  apart : Disjoint X Y
  eight : C.card = 8
  two : D.card = 2
  both : D ⊆ C

theorem Actual.rows {q : C22ProjectiveRoot} {p : Masks} (h : Actual q p) :
    ((keys p.1 0).card = 6 ∧ (keys p.1 1).card = 3) ∨
    ((keys p.1 1).card = 6 ∧ (keys p.1 0).card = 3) := by
  have ht := key_total p.1
  have hm := key_majority p.1
  rw [h.sizeU] at ht
  rw [h.maj] at hm
  omega

private theorem small_inside {A B : Keys} (hi : (A ∩ B).card = 2) (hb : B.card = 2) :
    B ⊆ A := by
  have hs : A ∩ B ⊆ B := fun _ hx => (Finset.mem_inter.mp hx).2
  have he : A ∩ B = B := Finset.eq_of_subset_of_card_le hs (by omega)
  intro i hi
  have ht : i ∈ A ∩ B := by rw [he]; exact hi
  exact (Finset.mem_inter.mp ht).1

theorem Actual.columns {q : C22ProjectiveRoot} {p : Masks} (h : Actual q p)
    (hn : ¬ Balanced p) :
    Disjoint (keys p.1 0) (keys p.1 1) ∧
      (((keys p.2 0).card = 8 ∧ (keys p.2 1).card = 2 ∧ keys p.2 1 ⊆ keys p.2 0) ∨
       ((keys p.2 1).card = 8 ∧ (keys p.2 0).card = 2 ∧ keys p.2 0 ⊆ keys p.2 1)) := by
  have hcut := EvenCenter.Upper.strict_physical q p h.fits h.defect
  have hmid := EvenCenter.Upper.no_middle h.fault
  have ht := key_total p.2
  have hm := key_majority p.2
  have hi := key_inter p.1
  have ha := h.sizeU
  have hb := h.sizeV
  unfold Balanced at hn
  refine ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)), ?_⟩
  by_cases he : (keys p.2 1).card = 2
  · exact Or.inl ⟨by omega, he, small_inside h.common he⟩
  · have hd : (keys p.2 0).card = 2 := by omega
    have hc := h.common
    rw [Finset.inter_comm] at hc
    exact Or.inr ⟨by omega, hd, small_inside hc hd⟩

/-- Exclusion condition for signals in the unequal row configuration. -/
@[expose] def ExcludeUnequal (q : C22ProjectiveRoot) : Prop :=
  ∀ {X Y C D : Keys} {A B : Signal}, Unequal X Y C D → ChannelsAt q X Y C D A B → False

private theorem exclude_columns {q : C22ProjectiveRoot} {p : Masks}
    (h : Actual q p) (hn : ¬ Balanced p) (kill : ExcludeUnequal q)
    {X Y : Keys} {A B : Signal} (hx : X.card = 6) (hy : Y.card = 3)
    (hxy : Disjoint X Y) (w : ChannelsAt q X Y (keys p.2 0) (keys p.2 1) A B) :
    False := by
  rcases (h.columns hn).2 with ⟨hc, hd, hi⟩ | ⟨hd, hc, hi⟩
  · exact kill ⟨hx, hy, hxy, hc, hd, hi⟩ w
  · have wt : ChannelsAt q X Y (keys p.2 1) (keys p.2 0) A (-B) := by
      refine ⟨w.left, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact w.right i (by simpa only [Pi.neg_apply, neg_ne_zero] using hi)
      · rw [← sub_eq_add_neg]
        exact w.minus
      · rw [sub_neg_eq_add]
        exact w.plus
      · exact fun h0 => w.nontrivial ⟨h0.1, neg_eq_zero.mp h0.2⟩
    exact kill ⟨hx, hy, hxy, hd, hc, hi⟩ wt

theorem Actual.balanced {q : C22ProjectiveRoot} {p : Masks}
    (h : Actual q p) (kill : ExcludeUnequal q) : Balanced p := by
  by_contra hn
  obtain ⟨A, B, w⟩ := physical_channels h.defect
  have hi := (h.columns hn).1
  rcases h.rows with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact exclude_columns h hn kill hx hy hi w
  · have wt : ChannelsAt q (keys p.1 1) (keys p.1 0)
        (keys p.2 0) (keys p.2 1) B A := by
      refine ⟨w.right, w.left, ?_, ?_, fun h0 => w.nontrivial ⟨h0.2, h0.1⟩⟩
      · rw [add_comm]
        exact w.plus
      · intro t ht
        have hz := w.minus t ht
        rw [← neg_sub, ft_wave]
        rw [ft_wave] at hz
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hz, neg_zero]
    exact exclude_columns h hn kill hy hx hi.symm wt

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
