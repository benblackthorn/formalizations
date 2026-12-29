module

public import Cyc22ReverseMirrorNoSeven
public import Cyc22ReverseMirrorMembership
public import Cyc22ReverseEndpoint

/-! The exact symmetric portion of the original reverse filter. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open scoped Classical

attribute [local instance] primeFact

/-- Some affine normalization realizes the prescribed symmetric four-position layer. -/
@[expose] def symmetricRows (U : Shore) : Prop :=
  ∃ (s t : Fin 2) (a b : F), s ≠ t ∧ b ≠ 0 ∧
    Layout (pulled a b (keys U s)) (pulled a b (keys U t)) ∧
    pulled a b (keys U t) = rowFour

/-- Selected positive sites with the symmetric row condition and majority at most six. -/
@[expose] noncomputable def selected (q : C22ProjectiveRoot) : Finset Masks :=
  ((other q).filter fun p => ¬ 6 < majority p.1).filter fun p => symmetricRows p.1

/-- Simultaneous affine normalization of the row layers and the eight-two column layers. -/
@[expose] def Normal (U V : Shore) : Prop :=
  ∃ (s t u v : Fin 2) (a b m n : F), s ≠ t ∧ u ≠ v ∧ b ≠ 0 ∧ n ≠ 0 ∧
    Layout (pulled a b (keys U s)) (pulled a b (keys U t)) ∧
    pulled a b (keys U t) = rowFour ∧ (keys V u).card = 8 ∧
    pulled m n (keys V v) = tips ∧ (pulled m n (keys V u))ᶜ = visible

private theorem column_order {V : Shore} (hv : V.card = 10) :
    ∃ u v : Fin 2, u ≠ v ∧ (keys V u).card = majority V ∧
      (keys V v).card + majority V = 10 := by
  have j := key_majority V
  have l := key_total V
  by_cases hh : (keys V 1).card ≤ (keys V 0).card
  · rw [max_eq_left hh] at j
    exact ⟨0,1,by decide,j,by omega⟩
  rw [max_eq_right (le_of_not_ge hh)] at j
  exact ⟨1,0,by decide,j,by omega⟩

theorem selected_iff {q : C22ProjectiveRoot} {U V : Shore} :
    (U,V) ∈ selected q ↔ Normal U V := by
  rw [selected,Finset.mem_filter]
  constructor
  · rintro ⟨hp,s,t,a,b,hr,hb,z,hy⟩
    obtain ⟨h,_,hc⟩ := reverse_split hp
    have hu := (row_sizes hr hb z).2.2
    have hv := (mem_shape.mp (Finset.mem_filter.mp h).1).2
    obtain ⟨u,v,hw,hl,hd⟩ := column_order (V := V) hv
    have h8 : majority V = 8 := by
      rcases hc with ⟨_,h8 | h7,_⟩ | ⟨h1,_⟩
      · exact h8
      · exact False.elim (no_seven (q := q) hr hw hb z hy (hl.trans h7)
          (by omega) (Finset.mem_filter.mp h).2.2)
      exact False.elim (Nat.zero_ne_one (hu.symm.trans h1))
    have hm := hl.trans h8
    obtain ⟨m,n,hn,ht,he⟩ := (unordered_pair (q := q) hr hw hb z hy hm (by omega)).mp hp
    exact ⟨s,t,u,v,a,b,m,n,hr,hw,hb,hn,z,hy,hm,ht,he⟩
  rintro ⟨s,t,u,v,a,b,m,n,hr,hc,hb,hn,z,hy,hm,hd,he⟩
  exact ⟨(eight_member (q := q) hr hc hb hn z hy hm hd).mpr he,s,t,a,b,hr,hb,z,hy⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
