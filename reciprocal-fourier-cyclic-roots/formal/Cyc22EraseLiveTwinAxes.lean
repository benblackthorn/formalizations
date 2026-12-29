module

public import Cyc22EraseLiveTwinFaces

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (layer width)
open Deck (Suit Fields face repeats retained)
open Tern (Feed one_face)

variable {q : ℂ} {X Y : Finset G}

/-- Translation of all four keys in a suit. -/
@[expose] def shift (I : Suit) (c : Key) : Suit := ⟨I.a+c,I.b+c,I.c+c,I.d+c⟩

/-- Dilation of a suit followed by translation. -/
@[expose] def move (I : Suit) (d c : Key) := shift (I.scale d) c

theorem shift_in (I : Suit) (c x : Key) : x+c ∈ (shift I c).keys ↔ x ∈ I.keys := by
  simp [shift,Suit.keys]

theorem affine_face (H : Finset Key) (sz : H.card = 4) :
    ∃ (j : Fin 4) (d : Key), d ≠ 0 ∧ H = (move (face j) d (3*keySum H)).keys := by
  let c := 3*keySum H
  let U := Finset.univ.filter (fun x : Key => x+c ∈ H)
  have read (x : Key) : x ∈ U ↔ x+c ∈ H := by simp [U]
  let p : Key ≃ Key :=
    { toFun := fun x => x+c
      invFun := fun y => y-c
      left_inv := fun x => add_sub_cancel_right x c
      right_inv := fun y => sub_add_cancel y c }
  have k := (LiveTwo.key_card p U H read).trans sz
  have e : (∑ x ∈ U, (x+c)) = ∑ y ∈ H, y := by
    refine Finset.sum_bij (fun x _ => p x) (fun x hx => (read x).mp hx)
      (fun _ _ _ _ l => p.injective l) ?_ (fun _ _ => rfl)
    intro y h
    obtain ⟨x,rfl⟩ := p.surjective y
    exact ⟨x,(read x).mpr h,rfl⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,k] at e
  have sum : keySum U + ((4 : ℕ) : Key)*(3*keySum H) = keySum H := e
  rw [← mul_assoc,show ((4 : ℕ) : Key)*3 = 1 by decide,one_mul] at sum
  have nil : keySum U = 0 := add_right_cancel (sum.trans (zero_add _).symm)
  obtain ⟨j,d,nz,g⟩ := Deck.complete U k nil
  refine ⟨j,d,nz,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  change x+c ∈ H ↔ x+c ∈ (shift ((face j).scale d) c).keys
  rw [← read,shift_in,g]

theorem orient (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (two : (Split.paired X).card = 2) :
    ∃ (U V : Finset G) (t : Slot) (i j : Fin 4) (d c : Key),
      Live q U V ∧ Feed X Y U V ∧ Shape U (table t) ∧ Fields V (face i) (move (face j) d c) ∧
      d ≠ 0 ∧ (t.1 = 0 ∨ c=0) ∧ repeats (face i) (move (face j) d c) = (Split.paired Y).card := by
  obtain ⟨t,U,Z,src,back,rows,size,keep⟩ := labeled hq live wide short two
  obtain ⟨i,V,hit,feed,rep,col,e,zero⟩ := one_face hq src size
  have cv : (layer Vᶜ false).card = 4 := ((size_eleven hit.2.1).2.2 true).trans col
  obtain ⟨j,d,nz,g⟩ := affine_face _ cv
  have f : Fields V (face i) (move (face j) d (3*keySum (layer Vᶜ false))) := ⟨e,g⟩
  refine ⟨U,V,t,i,j,d,3*keySum (layer Vᶜ false),hit,fun h => back (feed h),rows,f,nz,?_,
    (retained f).trans (rep.trans keep)⟩
  rcases alternative hq hit rows (proper t) col with yes|flat
  · exact Or.inr (by rw [← yes,zero,mul_zero])
  · exact Or.inl ((constant_only t).mp flat)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
