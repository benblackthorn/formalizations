module

public import Cyc22DigitsLabelCentralFlatJetDuoOrdinaryInk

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- A code uses all row maps. If the column reflection
fixes its input record, use only the square column slopes;
otherwise use every nonzero slope. -/
abbrev Words (I : Type) := I × Bool × Bool × (F × F) × (F × F)

variable {I : Type}

/-- Existence of an invertible affine placement of a basis configuration. -/
abbrev placements (base : I → DuoPlate) (e : Bool) (p : Masks) :=
  ∃ (w : I) (b c : Bool) (s a r d : F), a ≠ 0 ∧ d ∈ tilts e ∧
    ((base w).travel s a r d).face b c = p

/-- Uniqueness test for words obtained from the indexed affine placements. -/
abbrev DistinctWords (base : I → DuoPlate) (e : Bool) :=
  ∀ (w z : I) (s a r d S A R D : F), a ≠ 0 → d ∈ tilts e → A ≠ 0 → D ∈ tilts e →
    Same ((base w).travel s a r d) ((base z).travel S A R D) →
    w = z ∧ s = S ∧ a = A ∧ r = R ∧ d = D

/-- Mask pair drawn from the basis index, affine parameters and parities. -/
abbrev draw (base : I → DuoPlate) (l : Words I) : Masks :=
  ((base l.1).travel l.2.2.2.1.1 l.2.2.2.1.2 l.2.2.2.2.1 l.2.2.2.2.2).face
    l.2.1 l.2.2.1

theorem free_tilt {a : F} : a ∈ tilts false ↔ a ≠ 0 := by
  simp [tilts]

variable [Fintype I]

/-- Admissible parameter set for the indexed configurations. -/
abbrev alphabet (I : Type) [Fintype I] (e : Bool) : Finset (Words I) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (routings false ×ˢ routings e)))

theorem word_mem {w : I} {s a r d : F} {e : Bool} :
    (w,b,c,(s,a),(r,d)) ∈ alphabet I e ↔ a ≠ 0 ∧ d ∈ tilts e := by
  simp only [alphabet,routings,Finset.mem_product,Finset.mem_univ,true_and,free_tilt]

theorem draw_inj {base : I → DuoPlate} {e : Bool} (hc : ∀ w, (base w).Cleanly)
    (hu : DistinctWords base e) : Set.InjOn (draw base) ↑(alphabet I e) := by
  rintro ⟨w,b,c,⟨s,a⟩,r,d⟩ hx ⟨z,i,j,⟨S,A⟩,R,D⟩ hy he
  obtain ⟨ha,hd⟩ := word_mem.mp hx
  obtain ⟨hA,hD⟩ := word_mem.mp hy
  obtain ⟨hb,hi,hs⟩ := unface (b := b) (c := c) (i := i) (j := j)
    ((hc w).travel s ha r (tilt_ne hd)) ((hc z).travel S hA R (tilt_ne hD)) he
  obtain ⟨hw,hh,hr,hk,hl⟩ := hu w z s a r d S A R D ha hd hA hD hs
  rw [hw,hb,hi,hh,hr,hk,hl]

theorem draw_image (base : I → DuoPlate) (e : Bool) (S : Finset Masks)
    (h : ∀ p, p ∈ S ↔ placements base e p) : S = (alphabet I e).image (draw base) := by
  ext p
  rw [h,Finset.mem_image]
  constructor
  · rintro ⟨w,b,c,s,a,r,d,ha,hd,he⟩
    exact ⟨(w,b,c,(s,a),(r,d)),word_mem.mpr ⟨ha,hd⟩,he⟩
  rintro ⟨⟨w,b,c,⟨s,a⟩,r,d⟩,hm,he⟩
  obtain ⟨ha,hd⟩ := word_mem.mp hm
  exact ⟨w,b,c,s,a,r,d,ha,hd,he⟩

theorem draw_card (base : I → DuoPlate) (e : Bool) (S : Finset Masks)
    (hc : ∀ w, (base w).Cleanly) (hu : DistinctWords base e)
    (h : ∀ p, p ∈ S ↔ placements base e p) :
    S.card = Fintype.card I*2*2*110*(if e then 55 else 110) := by
  have hr : (routings e).card = if e then 55 else 110 := by
    rw [routings,Finset.card_product,Finset.card_univ,ZMod.card,tilt_size]
    cases e <;> decide
  rw [draw_image base e S h,Finset.card_image_of_injOn (draw_inj hc hu)]
  rw [alphabet,Finset.card_product,Finset.card_product,Finset.card_product,
    Finset.card_product,routing_card,hr]
  simp only [Finset.card_univ,show Fintype.card Bool = 2 by decide]
  ring

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
