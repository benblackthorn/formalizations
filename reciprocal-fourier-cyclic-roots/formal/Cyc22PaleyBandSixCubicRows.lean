module

public import Cyc22PaleyBandSixCubicCentres
public import Cyc22PaleyBandSixReadback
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

namespace Cubic

/-- Oriented cubic row mask from the shell and the selected direction. -/
@[expose] def row : ColLabel → Shore
  | (s,i,b) => facing (shell s (fourRay i)) (shorter s (fourRay i)) b

theorem shell_read (s d : F) :
    shell s d = arcs s d {3,-3,1,-1} := by
  ext x
  simp only [shell,shorter,Finset.mem_union,arcs,Finset.image_insert,
    Finset.image_singleton,Finset.mem_insert,Finset.mem_singleton,sub_eq_add_neg,
    neg_mul,one_mul,or_assoc]

theorem shell_size (s : F) {d : F} (hd : d ≠ 0) : (shell s d).card = 4 := by
  rw [shell_read,arc_card s hd]; decide

theorem row_inj : Function.Injective row := by
  rintro ⟨s,i,b⟩ ⟨t,j,c⟩ h
  simp only [row] at h
  obtain ⟨_,hw,rfl⟩ := facing_eq
    (by rw [short_size,shell_size s (four_ray_ne i)]; decide)
    (by rw [short_size,shell_size t (four_ray_ne j)]; decide) h
  obtain ⟨rfl,rfl⟩ := four_wings_unique (z := s) (w := t) (i := i) (j := j) hw
  rfl

theorem row_stats (r : ColLabel) : (row r).card = 6 ∧ majority (row r) = 4 := by
  obtain ⟨s,i,b⟩ := r
  have h := facing_stats (shell s (fourRay i)) (shorter s (fourRay i)) b
  rw [shell_size s (four_ray_ne i),short_size] at h
  exact ⟨h.1,h.2.1⟩

theorem signal (q : C22ProjectiveRoot) (s : F) (i : Fin 5) {k : F} {P N : Keys}
    (hp : tripleAt k P) (hn : tripleAt k N) :
    ∃ A B, ChannelsAt q (shell s (fourRay i)) (shorter s (fourRay i)) P N A B := by
  obtain ⟨x,y,z,he,rfl⟩ := read hp
  obtain ⟨a,b,c,hf,rfl⟩ := read hn
  exact ⟨_,_,channels q s k (fourRay i) x y z a b c (four_ray_ne i) he hf⟩

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
