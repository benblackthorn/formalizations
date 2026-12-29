module

public import Cyc22Shared93SignedMask
import Mathlib.Data.Finset.Card

public section

open scoped BigOperators

namespace Cyc22.GapTwo

open Shared93 Shared93.Dual Shared93.Orbit

namespace LocalRoute

/-- The physical smaller layer size and the number of repeated keys.
At equal sizes only bit false can present the first layer. -/
@[expose] def shape (L : Shore) (r u : ℕ) : Prop :=
  ∃ (l : Bool) (X Y : Finset Key), presents L l X Y ∧
    Y.card≤X.card ∧ (Y.card=X.card → l=false) ∧ Y.card=r ∧ (X ∩ Y).card=u

variable {L : Shore} {r u : ℕ} {l : Bool} {X Y : Finset Key}

theorem flip_side (h : presents L l X Y) : presents L (!l) Y X := by
  cases l <;> intro b t <;> cases b
  · exact h true t
  · exact h false t
  · exact h true t
  · exact h false t

theorem shape_unique {L : Shore} {r u s v : ℕ}
    (a : shape L r u) (b : shape L s v) : r=s ∧ u=v := by
  obtain ⟨l,X,Y,lo,o,_,sy,su⟩ := a
  obtain ⟨f,M,N,hi,d,_,sn,sv⟩ := b
  by_cases eq : l=f
  · subst f
    have x : X=M := Finset.ext fun t => (lo.zero t).symm.trans (hi.zero t)
    have y : Y=N := Finset.ext fun t => (lo.one t).symm.trans (hi.one t)
    rw [y] at sy
    rw [x,y] at su
    exact ⟨sy.symm.trans sn, su.symm.trans sv⟩
  · have flip : l= !f := by cases l <;> cases f <;> first | rfl | exact (eq rfl).elim
    subst l
    have rev := flip_side hi
    have x : X=N := Finset.ext fun t => (lo.zero t).symm.trans (rev.zero t)
    have y : Y=M := Finset.ext fun t => (lo.one t).symm.trans (rev.one t)
    rw [x,y] at o
    have e : M.card=N.card := le_antisymm o d
    rw [y] at sy
    rw [x,y,Finset.inter_comm] at su
    exact ⟨sy.symm.trans (e.trans sn), su.symm.trans sv⟩

/-- Take the keys directly at the two literal CRT bits. -/
@[expose] noncomputable def fiber (L : Shore) (b : Bool) : Finset Key :=
  Finset.univ.filter fun t => label b t ∈ L

/-- Size of the larger of the two local residue fibres. -/
@[expose] noncomputable def high (L : Shore) : ℕ :=
  max (fiber L false).card (L.card-(fiber L false).card)

/-- Size left after removing the larger fibre count. -/
@[expose] noncomputable def low (L : Shore) : ℕ := L.card-high L

/-- Number of keys represented on both local layers. -/
@[expose] noncomputable def shared (L : Shore) : ℕ :=
  L.card-(fiber L false ∪ fiber L true).card

theorem read_bits (L : Shore) : presents L false (fiber L false) (fiber L true) := by
  intro b t
  cases b
  · change label false t ∈ L ↔ t ∈ fiber L false
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]
  · change label true t ∈ L ↔ t ∈ fiber L true
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]

theorem read_high (L : Shore) : L.card-low L=high L := by
  have n := ((read_bits L).split (fun _ => 0)).1
  unfold low high
  omega

theorem read_shape (L : Shore) : shape L (low L) (shared L) := by
  have bits := read_bits L
  have sum := (bits.split (fun _ => 0)).1
  have union := Finset.card_union_add_card_inter (fiber L false) (fiber L true)
  have share : (fiber L false ∩ fiber L true).card = shared L := by
    unfold shared
    omega
  by_cases large : (fiber L true).card≤(fiber L false).card
  · exact ⟨false,fiber L false,fiber L true,bits,large,fun _ => rfl,by unfold low high; omega,share⟩
  · exact ⟨true,fiber L true,fiber L false,flip_side bits,by omega,fun eq => by omega,
      by unfold low high; omega,by rw [Finset.inter_comm,share]⟩

/-- Smaller column majority and overlap below the row minority. -/
@[expose] def firstTest (p : Cell) : Prop :=
  high p.2<high p.1 ∧ shared p.2<low p.1

/-- Minority decrease with enough room for shared row keys after the size gap. -/
@[expose] def secondTest (p : Cell) : Prop :=
  low p.2<low p.1 ∧ shared p.1<low p.2-(p.2.card-p.1.card)

/-- Disjunction of the two local comparison tests. -/
@[expose] def fires (p : Cell) : Prop :=
  if high p.2<high p.1 ∧ shared p.2<low p.1 then True else secondTest p

end LocalRoute

end Cyc22.GapTwo
