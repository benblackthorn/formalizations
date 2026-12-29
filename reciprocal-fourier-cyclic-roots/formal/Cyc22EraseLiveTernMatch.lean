module

public import Cyc22EraseLiveTernDisplay

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (width)
open Deck (Suit Fields face repeats residue)

variable {q : ℂ} {X Y : Finset G} {t : Ticket} {I H : Suit} {s : Chart}

theorem same_rows (rows : Rows X (portP t) (portR t)) (ok : Fits t I H s) :
    Rows X s.p s.r := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := rows
  rw [ok.1] at a c e f
  rw [ok.2.1] at b d g h
  exact ⟨a,b,c,d,e,f,g,h⟩

theorem at_scale (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (rows : Rows X (portP t) (portR t)) (slots : Fields Y I H) (ok : Fits t I H s) :
    ∃ V : Finset G, Live q X V ∧ Feed X Y X V ∧ AtChart X V s := by
  obtain ⟨d,nz,front,rear⟩ := ok.2.2
  obtain ⟨V,hit,feed,_,_,l,r,_⟩ := along hq live d 0 nz
  refine ⟨V,hit,feed,same_rows rows ok,?_,?_⟩
  · ext x
    erw [l,add_zero,slots.1,front,s.i.mul_in nz]
    exact Iff.rfl
  · ext x
    erw [r,add_zero,slots.2,rear,s.h.mul_in nz]
    exact Iff.rfl

theorem via_cover (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (rows : Rows X (portP t) (portR t)) (slots : Fields Y I H)
    (test : Covered t I H) : Fixed.Visit X Y := by
  rcases test with ⟨n,moving⟩|⟨j,bad⟩
  · obtain ⟨V,_,back,hit⟩ := at_scale hq live rows slots moving
    exact back (accepted hit)
  · obtain ⟨V,lv,_,st⟩ := at_scale hq live rows slots bad
    exact (failed hq lv st.1 st.2 (signed_stops j)).elim

/-- Coverage or nonuniformity test for two faces under a nonzero dilation. -/
abbrev testAt (t : Ticket) (i j : Fin 4) (d : Key) : Prop :=
  let I := face i
  let H := (face j).scale d
  let u := repeats I H
  d ≠ 0 → (u=0 ∨ u=2 ∨ u=4) →
    (∀ r : Key, r ≠ 0 → result (residue r) (portP t) (portR t) I H = 0) →
      Covered t I H ∨ ¬ Uniform (resultR (portP t) (portR t) I H)

theorem visit_if (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (three : (Split.paired X).card = 3)
    (rest : (Split.paired Y).card=0 ∨ (Split.paired Y).card=2 ∨ (Split.paired Y).card=4)
    (guard : ∀ (a : Ticket) (i j : Fin 4) (d : Key), testAt a i j d) :
    Fixed.Visit X Y := by
  obtain ⟨U,V,a,i,j,d,hit,back,atU,atV,nz,count,proof⟩ := orient hq live wide short three
  rw [← count] at rest
  exact back (via_cover hq hit atU atV
    ((guard a i j d nz rest proof.1).resolve_right (fun no => no proof.2)))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
