module

public import Cyc22DigitsLabelCentralFlatQuadSevenStage

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

open Unwind

variable {s t : Tile} {K L A B : Keys} {a d x w : F}

variable {k l : Hand} {p p' : Spin}

theorem decode_image (hp : p ∈ box k) (hp' : p' ∈ box l)
    (hm : showAt k p = showAt l p') : k = l := by
  obtain ⟨b,c,x,w,a,d⟩ := p
  obtain ⟨B,C,X,W,A,D⟩ := p'
  have ha : a ≠ 0 := allowed_unit (in_box.mp hp).1
  have hd : d ≠ 0 := allowed_unit (in_box.mp hp).2
  have hA : A ≠ 0 := allowed_unit (in_box.mp hp').1
  have hD : D ≠ 0 := allowed_unit (in_box.mp hp').2
  obtain ⟨_,_,hy,ht,hi,hj⟩ :=
    face_unique (b := b) (c := c) (b' := B) (c' := C)
      ((hand_frame k).travel x w ha hd) ((hand_frame l).travel X W hA hD) hm
  apply receive
  rw [← (ready_all k).travel x w ha hd,← (ready_all l).travel X W hA hD,
    hy,ht,hi,hj]

theorem box_inj (k : Hand) : Set.InjOn (showAt k) ↑(box k) := by
  rintro ⟨b,c,x,w,a,d⟩ hp ⟨B,C,X,W,A,D⟩ hp' he
  have ha : a ∈ allowed (modes k.1).1 := (in_box.mp hp).1
  have hd : d ∈ allowed (modes k.1).2 := (in_box.mp hp).2
  have hA : A ∈ allowed (modes k.1).1 := (in_box.mp hp').1
  have hD : D ∈ allowed (modes k.1).2 := (in_box.mp hp').2
  obtain ⟨hb,hc,hy,ht,hi,hj⟩ :=
    face_unique (b := b) (c := c) (b' := B) (c' := C)
      ((hand_frame k).travel x w (allowed_unit ha) (allowed_unit hd))
      ((hand_frame k).travel X W (allowed_unit hA) (allowed_unit hD)) he
  obtain ⟨sy,st,sn,sp,ry,_,rn,uy,un⟩ := ready_all k
  obtain ⟨hx,ha'⟩ := recover_parameters sy st ry uy ha hA hy ht
  have hn : changeKeys w d (hand k).nKeys = changeKeys W D (hand k).nKeys := by
    rw [Tile.nKeys,← move_inter w (allowed_unit hd),hi,hj,move_inter W (allowed_unit hD)]
  have hv : changeKeys w d (hand k).pKeys = changeKeys W D (hand k).pKeys := by
    rw [Tile.pKeys,← move_rest w (allowed_unit hd),hi,hj,move_rest W (allowed_unit hD)]
  obtain ⟨hw,hd'⟩ := recover_parameters sn sp rn un hd hD hn hv
  subst B C X W A D
  rfl

/-- Set of masks obtained from the allowed parameters of an oriented tile. -/
abbrev population (k : Hand) := (box k).image (showAt k)

theorem apart : Set.PairwiseDisjoint ↑(Finset.univ : Finset Hand) population := by
  intro k _ l _ hkl
  refine Finset.disjoint_left.mpr ?_
  intro m hm hm'
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨p',hp',he⟩ := Finset.mem_image.mp hm'
  exact hkl (decode_image hp hp' he.symm)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
