module

public import Cyc22PaleyBandSixUpperTieCosets
public import Cyc22PaleyNineMask
public import Cyc22PaleyBandSixFibres
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Tied

variable {M : Keys} {r : F}

theorem short_parent (z l : F) (hr : r ≠ 0) (hl : l ≠ 0)
    (p : ∀ x ∈ M, x = 0 ∨ x = r ∨ x = 2*r ∨ x = 4*r ∨ x = -2*r) :
    ∃ i, arcs z l M ⊆ longer (z+r*l) (fourRay i) ∧
      ({z} : Keys) ⊆ shorter (z+r*l) (fourRay i) := by
  have hh : arcs z l M ⊆ longer (z+r*l) (r*l) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    simp only [longer,Finset.mem_insert,Finset.mem_singleton]
    rcases p x hx with rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inl (by ring)))
    · exact .inl rfl
    · exact .inr (.inl (by ring))
    · exact .inr (.inr (.inr (.inl (by ring))))
    · exact .inr (.inr (.inr (.inr (by ring))))
  have hs : ({z} : Keys) ⊆ shorter (z+r*l) (r*l) := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    simp only [shorter,Finset.mem_insert,Finset.mem_singleton]
    exact .inr (by ring)
  have e (k d : F) : longer k (-d) = longer k d ∧ shorter k (-d) = shorter k d := by
    constructor <;> ext x <;>
      simp only [longer,shorter,Finset.mem_insert,Finset.mem_singleton,mul_neg,sub_neg_eq_add,
        ← sub_eq_add_neg,or_left_comm,or_comm]
  obtain ⟨i,hi⟩ := four_ray_cover _ (mul_ne_zero hr hl)
  refine ⟨i,?_⟩
  rcases hi with hi|hi
  · rw [hi]
    exact ⟨hh,hs⟩
  · rw [hi,(e _ _).1,(e _ _).2]
    exact ⟨hh,hs⟩

theorem noncentral (z : F) {l : F} (hl : l ≠ 0) (t : Bool)
    (hm : M.card = 5) {m b d : F} (hn : m ≠ 0) (h : Quintic M m 0 b (6*m*b) d) :
    facing (arcs z l M) {z} t ∈ Finset.univ.biUnion cut := by
  rw [Finset.mem_biUnion]
  obtain ⟨r,hr,p⟩ := progression hn hm h
  obtain ⟨i,h₁,h₂⟩ := short_parent z l hr hl p
  refine ⟨(z+r*l,i,t),Finset.mem_univ _,?_⟩
  rw [cut,Finset.mem_powersetCard]
  constructor
  · cases t <;> simp only [facing,colMask]
    · exact pack_sub (by rw [pack_even]; exact h₁) (by rw [pack_odd]; exact h₂)
    · exact pack_sub (by rw [pack_even]; exact h₂) (by rw [pack_odd]; exact h₁)
  · rw [(facing_stats _ _ _).1,arc_card z hl,hm,Finset.card_singleton]

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
