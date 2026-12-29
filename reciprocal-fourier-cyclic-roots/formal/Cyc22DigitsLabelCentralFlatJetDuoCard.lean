module

public import Cyc22DigitsLabelCentralFlatJetDuoUnpack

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

/-- Basis tag with parity choices and two affine parameter pairs. -/
abbrev Address := Tag × Bool × Bool × (F × F) × (F × F)

/-- Allowable parameters for the tagged configurations. -/
def choices : Finset Address :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (routings false ×ˢ routings false)))

attribute [local irreducible] choices

/-- Mask pair reconstructed from the tagged affine address. -/
abbrev unpackAddress (l : Address) : Masks :=
  ((tagged l.1).travel l.2.2.2.1.1 l.2.2.2.1.2 l.2.2.2.2.1 l.2.2.2.2.2).face
    l.2.1 l.2.2.1

theorem choice_mem {w : Tag} {s a r d : F} :
    (w,b,c,(s,a),(r,d)) ∈ choices ↔ a ≠ 0 ∧ d ≠ 0 := by
  simp [choices,routings,tilts]

theorem choice_inj : Set.InjOn unpackAddress ↑choices := by
  rintro ⟨w,b,c,⟨s,a⟩,r,d⟩ hx ⟨z,i,j,⟨S,A⟩,R,D⟩ hy he
  obtain ⟨ha,hd⟩ := choice_mem.mp hx
  obtain ⟨hA,hD⟩ := choice_mem.mp hy
  obtain ⟨hw,hb,hc,hs,hu,hr,hv⟩ :=
    unpack (w := w) (z := z) (b := b) (c := c) (i := i) (j := j)
      (s := s) (S := S) (r := r) (R := R) ha hd hA hD he
  rw [hw,hb,hc,hs,hu,hr,hv]

theorem choice_image (q : C22ProjectiveRoot) :
    sectorMasks q 3 = choices.image unpackAddress := by
  ext p
  rw [physical,Finset.mem_image]
  constructor
  · rintro ⟨w,b,c,s,a,r,d,ha,hd,he⟩
    exact ⟨(w,b,c,(s,a),(r,d)),choice_mem.mpr ⟨ha,hd⟩,he⟩
  rintro ⟨⟨w,b,c,⟨s,a⟩,r,d⟩,hm,he⟩
  obtain ⟨ha,hd⟩ := choice_mem.mp hm
  exact ⟨w,b,c,s,a,r,d,ha,hd,he⟩

theorem routing_card : (routings false).card = 110 := by
  rw [routings,Finset.card_product,Finset.card_univ,ZMod.card,tilt_size]
  decide

/-- Six oriented seeds; two labelled parity choices on
each shore; two independent affine actions of size 110. -/
theorem ordered_three (q : C22ProjectiveRoot) : (sectorMasks q 3).card = 290400 := by
  rw [choice_image,Finset.card_image_of_injOn choice_inj]
  rw [choices,Finset.card_product,Finset.card_product,Finset.card_product,
    Finset.card_product,routing_card,
    show (Finset.univ : Finset Tag).card = 6 by decide,
    show (Finset.univ : Finset Bool).card = 2 by decide]

theorem three_live (q : C22ProjectiveRoot) :
    jointIn q (sectorMasks q 3) = sectorMasks q 3 := by
  ext p
  rw [jointIn_mem]
  exact ⟨And.left,fun h => ⟨h,(three_filled q).joint h⟩⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
