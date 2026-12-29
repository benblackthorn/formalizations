module

public import Cyc22TwelveOrdinaryLines
public import Cyc22TwelveSingleProduct

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

namespace Palette

/-- Residues whose palette points lie on the specified line. -/
@[expose] def fibre (l : Fin 8) : Finset K :=
  Finset.univ.filter fun x => hit l (shade x)

theorem fibre_mem {l : Fin 8} {x : K} : x ∈ fibre l ↔ hit l (shade x) := by
  simp [fibre]

theorem fibre_size (l : Fin 8) :
    (fibre l).card = if l = 4 ∨ l = 6 ∨ l = 7 then 4 else 5 := by
  unfold fibre
  rw [filtered (hit l)]
  simp only [mass_read]
  exact sizes l

theorem aligned_of_read {a b D : ℂ} {x y z : K} (hn : a ≠ 0 ∨ b ≠ 0)
    (hx : a * chi x + b * chi (x-1) = D)
    (hy : a * chi y + b * chi (y-1) = D)
    (hz : a * chi z + b * chi (z-1) = D) :
    aligned (shade x) (shade y) (shade z) := by
  have dif (u : K) (h : a * chi u + b * chi (u-1) = D) :
      a * (chi u - chi x) + b * (chi (u-1) - chi (x-1)) = 0 := by
    calc
      _ = (a * chi u + b * chi (u-1)) - (a * chi x + b * chi (x-1)) := by ring
      _ = 0 := by rw [h,hx,sub_self]
  have p := cross_mul hn (dif y hy) (dif z hz)
  rw [right_read z,right_read x,right_read y,left_read y,left_read x,left_read z] at p
  unfold aligned
  exact_mod_cast p

theorem collinear_cover {C : Finset K} (hC : C.card = 4)
    {a b D : ℂ} (hn : a ≠ 0 ∨ b ≠ 0)
    (hl : ∀ x ∈ C, a * chi x + b * chi (x-1) = D) :
    ∃ l : Fin 8, C ⊆ fibre l := by
  obtain ⟨x,hx,y,hy,hne⟩ := two_colours hC
  have hal (z : K) (hz : z ∈ C) := aligned_of_read hn (hl x hx) (hl y hy) (hl z hz)
  rcases collinear (shade x) (shade y) hne with ⟨l,h⟩ | ⟨small,h⟩
  · exact ⟨l,fun z hz => fibre_mem.mpr (h _ (hal z hz))⟩
  · exact False.elim (not_light hC small fun z hz => h _ (hal z hz))

theorem collinear_lift {C : Finset K} {l : Fin 8} (sub : C ⊆ fibre l) :
    ∃ a b D : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ C, a * chi x + b * chi (x-1) = D := by
  refine ⟨coeffA l,coeffB l,intercept l,?_,?_⟩
  · rcases nontrivial l with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  · intro x hx
    have h := fibre_mem.mp (sub hx)
    unfold hit at h
    rw [right_read x,left_read x]
    exact_mod_cast h

end Palette

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
