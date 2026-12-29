module

public import Cyc22ReversePaleyThree

/-! Four sites force every pair of signed columns to have zero affine area. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- All indicated three-site areas vanish on the selected columns. -/
@[expose] def Flat (E D : Keys) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, ∀ a ∈ D, ∀ b ∈ D, area x y z a b = 0

theorem SignedWord.four {q : C22ProjectiveRoot} {k : F} {E D : Keys} {w : Signal}
    (h : SignedWord q k E D w) (hk : k ≠ 0) (he : E.card = 4) : Flat E D := by
  intro x hx y hy z hz a ha b hb
  by_contra hd
  have hxy : x ≠ y := by rintro rfl; exact hd (by simp [area,gap])
  have hxz : x ≠ z := by rintro rfl; exact hd (by simp [area,gap])
  have hyz : y ≠ z := by rintro rfl; exact hd (by simp [area])
  have hs : ({x,y,z} : Keys) ⊆ E := by
    intro e ha'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact hx
    · exact hy
    exact hz
  obtain ⟨u,_,_,hu⟩ := last_member hs (by simp [he,hxy,hxz,hyz])
  let f := fun e => gap x z b * gap x e a - gap x z a * gap x e b
  let g := fun e => gap x y a * gap x e b - gap x y b * gap x e a
  have hf : Silent w f :=
    ((h.gap_test x ha).times (gap x z b)).diff ((h.gap_test x hb).times (gap x z a))
  have hg : Silent w g :=
    ((h.gap_test x hb).times (gap x y a)).diff ((h.gap_test x ha).times (gap x y b))
  have hm {r : F} (hr : r ∈ E) (hi : r ≠ u) : r=x ∨ r=y ∨ r=z := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hu r hr hi
  apply h.no_grid (u := u) hk hd
  intro v hv hi
  rcases hm hv hi with h0 | h0 | h0
  · subst v
    refine ⟨_,((h.flat (area x y z a b)).diff hf).diff hg,?_⟩
    intro e h1 h2
    rcases hm h1 h2 with h3 | h3 | h3 <;> subst e <;>
      simp [hxy.symm,hxz.symm,f,g,area,gap] <;> ring
  · subst v
    refine ⟨f,hf,?_⟩
    intro e h1 h2
    rcases hm h1 h2 with h3 | h3 | h3 <;> subst e <;>
      simp [hxy,hyz.symm,f,area,gap] <;> ring
  subst v
  refine ⟨g,hg,?_⟩
  intro e h1 h2
  rcases hm h1 h2 with h3 | h3 | h3 <;> subst e <;>
    simp [hxz,hyz,g,area,gap] <;> ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
