module

public import Cyc22SquareKeelFlat65

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- A choice passing both the shadow and flatness tests must occur in the table. -/
abbrev narrow65 (p : Rig) (Z : FiveSlots) (b : Bool) :=
  shadow p Z b=false ∨ occurs p Z b ∨ flat65 p Z b=false

/-- Check both modes for each increasing triple following the given two-key prefix. -/
abbrev window65 (p : Rig) (k : Fin 36) :=
  ∀ c : Key,(prefixKeys k).2.val<c.val →
  ∀ d : Key,c.val<d.val →
  ∀ e : Key,d.val<e.val →
  ∀ b : Bool,narrow65 p ⟨(prefixKeys k).1,(prefixKeys k).2,c,d,e⟩ b

/-- The table covers every prefix window whenever the pruning determinant vanishes. -/
@[expose] def Safe (p : Rig) := p.prune=0 → ∀ k,window65 p k

theorem inert65 (p : Rig) (h : p.prune≠0) : Safe p :=
  fun f => (h f).elim

theorem after65 {p : Rig} {Z : FiveSlots} {b : Bool} (s : Safe p)
    (h : rising Z) (f : p.prune=0)
    (t : shadow p Z b=true) (v : flat65 p Z b=true) : occurs p Z b := by
  obtain ⟨a,c,d,e⟩ := h
  have last := bound11 Z.m
  obtain ⟨i,r⟩ := prefixes Z.i Z.j a (by omega)
  have j := s f i
  unfold window65 at j
  rw [r] at j
  have hh : narrow65 p Z b := j Z.k c Z.l d Z.m e b
  rcases hh with l|l|l
  · rw [t] at l
    cases l
  · exact l
  · rw [v] at l
    cases l

set_option maxRecDepth 4096 in
theorem tier65_in {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (s : ∀ p : Rig, p.ok → Safe p) : tier q 6 5 ⊆ lists65 := by
  intro c hp
  obtain ⟨x,y,p,Z,k,z,u,rfl⟩ := every65 hp
  obtain ⟨f,t⟩ := print65_required hq k z hp
  exact inverse65 u (after65 (s p k) z f t (print65_flat hq k z hp))

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
