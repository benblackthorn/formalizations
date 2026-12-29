module

public import Cyc22SquareTideSingletonBranches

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

/-- Layer bits, translations and two key sets for the singleton case. -/
abbrev TicketOne := Bool × Key × Bool × Key × Finset Key × Finset Key

/-- The permitted second layer bits, restricted to false when s is five. -/
@[expose] def highBits (s : ℕ) := Finset.univ.filter (fun f : Bool => s=5 → f=false)

/-- Recover the two shores represented by a singleton case. -/
@[expose] def showOne (d : TicketOne) : Cell :=
  (rowOne d.1 d.2.1 d.2.2.2.2.1,colOne d.2.2.1 d.2.2.2.1 d.2.2.2.2.2)

/-- All singleton cases satisfying either condition, with the allowed layer choices. -/
@[expose] def ticketsOne (s : ℕ) : Finset TicketOne :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (highBits s ×ˢ
    (Finset.univ ×ˢ (oppositeDeck s ∪ colorDeck s))))

theorem ticketOne_read {s : ℕ} {l f : Bool} {a h : Key} {Z N : Finset Key} :
    (l,a,f,h,Z,N)∈ticketsOne s ↔
      (s=5 → f=false) ∧ Z.card=2 ∧ 0∉Z ∧ N.card=s ∧ 0∉N ∧ duet Z N := by
  simp only [ticketsOne,highBits,Finset.mem_product,Finset.mem_filter,
    Finset.mem_univ,true_and,decks_read]

theorem ticketsOne_exact {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {s : ℕ} (t : 1<s) (w : s≤5) :
    slab q 1 s=(ticketsOne s).image showOne := by
  ext p
  rw [Finset.mem_image]
  constructor
  · intro k
    obtain ⟨l,a,f,h,Z,N,z,d,c,u,e,g,b⟩ := singleton_preimage hq k
    exact ⟨(l,a,f,h,Z,N),ticketOne_read.mpr ⟨e,z,d,c,u,g⟩,b⟩
  · rintro ⟨⟨l,a,f,h,Z,N⟩,k,rfl⟩
    obtain ⟨e,z,d,c,u,g⟩ := ticketOne_read.mp k
    exact (one_sensor hq t w l f a h z c u e).mpr ⟨d,g⟩

theorem ticketsOne_inj {s : ℕ} (w : s≤5) :
    Set.InjOn showOne (ticketsOne s) := by
  rintro ⟨l,a,f,h,Z,N⟩ k ⟨l',a',f',h',T,R⟩ b g
  obtain ⟨e,z,_,c,u,_⟩ := ticketOne_read.mp k
  obtain ⟨e',z',_,c',u',_⟩ := ticketOne_read.mp b
  have x : rowOne l a Z=rowOne l' a' T := congrArg Prod.fst g
  have y : colOne f h N=colOne f' h' R := congrArg Prod.snd g
  obtain ⟨rfl,rfl,rfl⟩ := rowOne_inverse z z' x
  obtain ⟨rfl,rfl,rfl⟩ := colOne_inverse w c c' u u' e e' y
  rfl

end Tide
end Regular
end Grading
end Cyc22.Rect
