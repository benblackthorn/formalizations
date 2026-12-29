module

public import Cyc22PaleyBandSixUpperReturnRows
public import Cyc22PaleyBandSixUpperTransport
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

namespace Return

variable {P N : Keys} {d : F}

theorem axial_transfer (k : F) (hd : d ≠ 0) (i : Fin 5) :
    ∃ p, arcs k d (fourTriple 0 i) = fourTriple k p := by
  obtain ⟨p,hp⟩ := wings k hd (four_ray_ne i)
  refine ⟨p,?_⟩
  change arcs k d (insert 0 (fourWings 0 i)) = insert k (fourWings k p)
  rw [hp]
  simp only [arcs,fourWings,Finset.image_insert,Finset.image_singleton,zero_add,
    zero_sub,zero_mul,add_zero]

theorem axial_columns (k : F) (hd : d ≠ 0) (h : P ≠ N)
    (hp : ∃ i, P = fourTriple 0 i) (hn : ∃ j, N = fourTriple 0 j) :
    pack (arcs k d P) (arcs k d N) ∈ Finset.univ.image heart := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hn
  obtain ⟨p,h₁⟩ := axial_transfer k hd i
  obtain ⟨n,h₂⟩ := axial_transfer k hd j
  have he : p ≠ n := by
    intro e
    subst n
    have t := congrArg (peel k d) (h₁.trans h₂.symm)
    rw [peel_unique k hd,peel_unique k hd] at t
    exact h t
  rw [h₁,h₂]
  exact Finset.mem_image.mpr ⟨(k,⟨(p,n),he⟩),Finset.mem_univ _,rfl⟩

theorem long_columns (k : F) (hd : d ≠ 0)
    (h : ∃ l : F, l ≠ 0 ∧ P = X (-3*l) l ∧ N = Y (-3*l) l) :
    pack (arcs k d P) (arcs k d N) ∈ Finset.univ.image rowMask := by
  obtain ⟨l,hl,h₁,h₂⟩ := h
  obtain ⟨i,hi⟩ := step_onto _ (mul_ne_zero hl hd)
  rw [h₁,h₂,lift_X,lift_Y,← hi]
  exact Finset.mem_image.mpr ⟨(k+(-3*l)*d,i),Finset.mem_univ _,rfl⟩

end Return

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
