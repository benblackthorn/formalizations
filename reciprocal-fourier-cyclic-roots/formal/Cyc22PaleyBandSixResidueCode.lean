module

public import Cyc22PaleyBandSixResidueMasks
import Mathlib.Data.Finset.Card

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

namespace Residues

theorem row_inj : Function.Injective row := by
  rintro ⟨z,t,b⟩ ⟨w,s,c⟩ h
  simp only [row] at h
  obtain ⟨he,hw,rfl⟩ := facing_eq
    (by rw [five,Finset.card_singleton]; decide)
    (by rw [five,Finset.card_singleton]; decide) h
  have hz := Finset.singleton_inj.mp hw
  subst w
  cases t <;> cases s
  · rfl
  · exact (side_ne z he).elim
  · exact (side_ne z he.symm).elim
  · rfl

theorem col_inj : Function.Injective col := by
  rintro ⟨z,i,b,c⟩ ⟨w,j,s,t⟩ h
  simp only [col] at h
  obtain ⟨he,hw,rfl⟩ := facing_eq
    (by rw [four,short_size]; decide)
    (by rw [four,short_size]; decide) h
  obtain ⟨rfl,rfl⟩ := four_wings_unique (z := z) (w := w) (i := i) (j := j) hw
  have hh := arc_inj z (four_ray_ne i) he
  have hi : ∀ u v, highs u = highs v → u = v := by decide
  rw [hi b s hh]

theorem row_data (u : Pool) :
    (row u).card = 6 ∧ majority (row u) = 5 ∧ doubles (row u) = 0 := by
  obtain ⟨z,t,c⟩ := u
  have h := facing_stats (arcs z (direction t) squares) {z} c
  rw [five,Finset.card_singleton] at h
  have he : (arcs z (direction t) squares ∩ {z} : Keys) = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hr,hs⟩ := Finset.mem_inter.mp hx
      exact (not_centre z t ((Finset.mem_singleton.mp hs) ▸ hr)).elim
    · simp
  rw [he,Finset.card_empty] at h
  exact h

theorem col_data (v : Rays) :
    (col v).card = 6 ∧ majority (col v) = 4 ∧ doubles (col v) = 0 := by
  obtain ⟨k,i,b,c⟩ := v
  have h := facing_stats (arcs k (fourRay i) (highs b)) (shorter k (fourRay i)) c
  have he : (arcs k (fourRay i) (highs b) ∩ shorter k (fourRay i)) = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hp,hn⟩ := Finset.mem_inter.mp hx
      rw [arcs] at hp
      rw [← small_read,arcs] at hn
      obtain ⟨p,pp,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨n,nn,e⟩ := Finset.mem_image.mp hn
      have hf : Disjoint (highs b) normD := by cases b <;> decide
      exact (Finset.disjoint_left.mp hf pp ((affine_inj k (four_ray_ne i) e) ▸ nn)).elim
    · simp
  rw [four,short_size,he,Finset.card_empty] at h
  exact h

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
