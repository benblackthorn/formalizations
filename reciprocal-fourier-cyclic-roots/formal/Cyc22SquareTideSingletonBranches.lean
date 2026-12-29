module

public import Cyc22SquareTideSingletonPreimage
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The s-element sets of nonzero keys. -/
@[expose] def nonzeroPacket (s : ℕ) : Finset (Finset Key) :=
  Finset.powersetCard s ((Finset.univ : Finset Key).erase 0)

theorem nonzero_read {s : ℕ} {T : Finset Key} :
    T∈nonzeroPacket s ↔ T.card=s ∧ 0∉T := by
  rw [nonzeroPacket,Finset.mem_powersetCard]
  constructor
  · rintro ⟨h,c⟩
    exact ⟨c,fun z => (Finset.mem_erase.mp (h z)).1 rfl⟩
  · rintro ⟨c,n⟩
    refine ⟨?_,c⟩
    intro i u
    exact Finset.mem_erase.mpr ⟨fun e => n (e ▸ u),Finset.mem_univ _⟩

/-- Pairs of symmetric sets of nonzero keys of sizes two and s. -/
@[expose] def oppositeDeck (s : ℕ) :=
  ((nonzeroPacket 2).filter symmetricKeys) ×ˢ
    ((nonzeroPacket s).filter symmetricKeys)

/-- Pairs of nonzero key sets passing the two color conditions at sizes two and s. -/
@[expose] def colorDeck (s : ℕ) :=
  ((nonzeroPacket 2).filter oneColor) ×ˢ
    ((nonzeroPacket s).filter fullColor)

theorem distinct_decks (s : ℕ) : Disjoint (oppositeDeck s) (colorDeck s) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨Z,N⟩ f g
  unfold oppositeDeck at f
  unfold colorDeck at g
  obtain ⟨k,h⟩ := Finset.mem_filter.mp (Finset.mem_product.mp f).1
  have t := (Finset.mem_filter.mp (Finset.mem_product.mp g).1).2
  obtain ⟨a,b,d,rfl⟩ := Finset.card_eq_two.mp (nonzero_read.mp k).1
  exact exclusive a b d h t

theorem decks_read {s : ℕ} {Z N : Finset Key} :
    (Z,N)∈oppositeDeck s ∪ colorDeck s ↔
      Z.card=2 ∧ 0∉Z ∧ N.card=s ∧ 0∉N ∧ duet Z N := by
  simp only [Finset.mem_union,oppositeDeck,colorDeck,Finset.mem_product,
    Finset.mem_filter,nonzero_read,duet]
  constructor
  · rintro (⟨⟨⟨z,a⟩,p⟩,⟨⟨n,b⟩,t⟩⟩|⟨⟨⟨z,a⟩,p⟩,⟨⟨n,b⟩,t⟩⟩)
    · exact ⟨z,a,n,b,Or.inl ⟨p,t⟩⟩
    · exact ⟨z,a,n,b,Or.inr ⟨p,t⟩⟩
  · rintro ⟨z,a,n,b,(⟨p,t⟩|⟨p,t⟩)⟩
    · exact Or.inl ⟨⟨⟨z,a⟩,p⟩,⟨⟨n,b⟩,t⟩⟩
    · exact Or.inr ⟨⟨⟨z,a⟩,p⟩,⟨⟨n,b⟩,t⟩⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
