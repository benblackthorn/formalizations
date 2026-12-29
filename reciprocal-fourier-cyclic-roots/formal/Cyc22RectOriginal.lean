module

public import Cyc22RectCase
public import Cyc22GapTwoLocalGeometry

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

/-- Both physical layer cardinalities, from the actual CRT addresses.
The tie rule is needed for canonical recovery but not for rank. -/
theorem original_bits (L : Shore) :
    ∃ (l : Bool) (X Y : Finset Key), presents L l X Y ∧
      Y.card≤X.card ∧ (Y.card=X.card → l=false) ∧
      X.card=high L ∧ Y.card=low L ∧ (X ∩ Y).card=shared L := by
  obtain ⟨l,X,Y,h,ord,tie,y,u⟩ := read_shape L
  have sum := (h.split (fun _ => 0)).1
  have long := read_high L
  exact ⟨l,X,Y,h,ord,tie,by omega,y,u⟩

/-- The short-tag zero case for arbitrary widths and an actual
same-root Fourier matrix. In particular this does not require n=m+2. -/
theorem untagged_rank {q : ℂ} (hq : IsPrimitiveRoot q 22) (L H : Shore)
    (ordered : L.card≤H.card)
    (fitL : high L + shared H ≤ H.card)
    (fitH : high H + shared L ≤ H.card)
    (untagged : ¬fires (L,H)) :
    (block q L H).rank=L.card := by
  obtain ⟨l,X,Y,lo,ord,_,x,y,u⟩ := original_bits L
  obtain ⟨f,M,N,hi,_,_,m,n,v⟩ := original_bits H
  have noA : ¬(high H<high L ∧ shared H<low L) := by
    intro a
    apply untagged
    change (if high H<high L ∧ shared H<low L then True else secondTest (L,H))
    rw [ite_eq_left a]; exact True.intro
  have noB : ¬(low H<low L ∧ shared L<low H-(H.card-L.card)) := by
    intro b
    apply untagged
    change (if high H<high L ∧ shared H<low L then True else secondTest (L,H))
    rw [ite_eq_right noA]
    exact b
  apply layer_rank hq lo hi ord ordered
  · rw [x,v]; exact fitL
  · rw [m,u]; exact fitH
  · rw [m,x,v,y]; exact noA
  · rw [n,y,u]; exact noB

end Cyc22.Rect
