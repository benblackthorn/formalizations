module

public import Cyc22ReversePaleyApart

/-! Every site belongs to one of two two-element classes in its original coordinate. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

variable {E D : Keys}

theorem Flat.pair_class (h : Flat E D) (he : E.card = 4) (hd : D.card = 3) :
    ∃ A B : Keys, A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧ A ∪ B = E ∧
      (∀ x ∈ A, ∀ y ∈ A, Twins D x y) ∧ (∀ x ∈ B, ∀ y ∈ B, Twins D x y) := by
  obtain ⟨x,hx,y,hy,a,ha,hn⟩ := h.separating he hd
  let A : Keys := E.filter fun e => word e a = word x a
  let B : Keys := E.filter fun e => word e a = word y a
  have hi : ∀ z ∈ A, Twins D x z := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact h.same ha hx hy h1 hn.symm h2
  have hj : ∀ z ∈ B, Twins D y z := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact h.same ha hy hx h1 hn h2
  have ht := Finset.disjoint_left.mp (h.apart he hd)
  have hu := twin_bound hd (ht hx) hi
  have hv := twin_bound hd (ht hy) hj
  have hg : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    exact hn ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hw).2)
  have hs : A ∪ B = E := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with j | j <;> exact (Finset.mem_filter.mp j).1
    intro hz
    apply Finset.mem_union.mpr
    rcases h.cover he hd hx hy ha hn hz with j | j
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz,(j a ha).symm⟩)
    exact Or.inr (Finset.mem_filter.mpr ⟨hz,(j a ha).symm⟩)
  have hh := congrArg Finset.card hs
  rw [Finset.card_union_of_disjoint hg] at hh
  exact ⟨A,B,by omega,by omega,hg,hs,fun _ i _ j => (hi _ i).symm.trans (hi _ j),
    fun _ i _ j => (hj _ i).symm.trans (hj _ j)⟩

/-- Partition of four residues into two pairs agreeing on all indicated digits. -/
@[expose] def Paired (E D : Keys) : Prop :=
  ∃ x y z u : F, x ≠ y ∧ z ≠ u ∧ Disjoint ({x,y} : Keys) {z,u} ∧
    E = ({x,y} : Keys) ∪ {z,u} ∧ Twins D x y ∧ Twins D z u

theorem Flat.paired (h : Flat E D) (he : E.card = 4) (hd : D.card = 3) :
    Paired E D := by
  obtain ⟨A,B,h1,h2,h3,h4,h5,h6⟩ := h.pair_class he hd
  obtain ⟨x,y,hxy,rfl⟩ := TwoDouble.two_points h1
  obtain ⟨z,u,hzu,rfl⟩ := TwoDouble.two_points h2
  exact ⟨x,y,z,u,hxy,hzu,h3,h4.symm,h5 x (by simp) y (by simp),
    h6 z (by simp) u (by simp)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
