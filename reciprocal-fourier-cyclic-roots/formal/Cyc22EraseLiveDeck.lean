module

public import Cyc22EraseLiveFlight

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split (layer width)

variable {q : ℂ} {X Y : Finset G}

/-- Odd layer of V and even layer of its complement prescribed by two suits. -/
@[expose] def Fields (V : Finset G) (I H : Suit) : Prop :=
  layer V true = I.keys ∧ layer Vᶜ false = H.keys

/-- Number of keys in the first suit absent from the second. -/
@[expose] def repeats (I H : Suit) := (H.keysᶜ ∩ I.keys).card

theorem retained {I H : Suit} (f : Fields Y I H) :
    repeats I H = (Split.paired Y).card := by
  unfold repeats Split.paired
  erw [← f.1,← f.2,bit_compl,compl_compl]
  rfl

theorem normalize (hq : IsPrimitiveRoot q 22) {M : Finset Key} (shape : Other M)
    (live : Live q (rows M) Y) (col : (layer Y true).card = 4) :
    ∃ (i j : Fin 4) (d : Key) (V : Finset G), d ≠ 0 ∧ Live q (rows M) V ∧
      Fields V (face i) ((face j).scale d) ∧
      repeats (face i) ((face j).scale d) = (Split.paired Y).card := by
  obtain ⟨S,ls,rs,cs,zs⟩ := centre hq live col
  obtain ⟨i,r,nr,e⟩ := complete _ cs zs
  obtain ⟨V,lv,rv,cv,test,sum⟩ := flight hq ls r 0 nr
  have ev : layer V true = (face i).keys := by
    ext x
    erw [test,add_zero,e,(face i).mul_in nr x]
    exact Iff.rfl
  rw [zs,mul_zero,add_zero] at sum
  have zero := cancel _ _ nr sum.symm
  rw [equal_centres hq shape lv (cv.trans cs)] at zero
  have size : (layer Vᶜ false).card = 4 :=
    ((size_eleven lv.2.1).2.2 true).trans (cv.trans cs)
  obtain ⟨j,d,nd,ej⟩ := complete _ size zero
  have atV : Fields V (face i) ((face j).scale d) := ⟨ev,ej⟩
  exact ⟨i,j,d,V,nd,lv,atV,(retained atV).trans (rv.trans rs)⟩

theorem on_faces (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (one : (Split.paired X).card = 1) :
    ∃ (n : Fin 5) (i j : Fin 4) (d : Key) (V : Finset G), d ≠ 0 ∧
      Live q (rows (row n)) V ∧ Fields V (face i) ((face j).scale d) ∧
      repeats (face i) ((face j).scale d) = (Split.paired Y).card := by
  obtain ⟨M,U,shape,live,col,keep⟩ := pivot_normal hq src wide short one
  obtain ⟨i,j,d,V,ne,actual,f,stays⟩ := normalize hq shape live col
  obtain ⟨n,rfl⟩ := tabulated shape
  exact ⟨n,i,j,d,V,ne,actual,f,stays.trans keep⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
