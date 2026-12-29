module

public import Cyc22TwelveOrdinaryIncidence
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

open Palette

/-- Choose four actual labels in a heavy line. Coincident colours never
    identify two distinct labels. -/
@[expose] def ordinary : Finset (Finset K) :=
  Finset.univ.biUnion (fun l : Fin 8 => (Palette.fibre l).powersetCard 4)

theorem ordinary_mem {C : Finset K} :
    C ∈ ordinary ↔ C.card = 4 ∧ ∃ a b D : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x ∈ C, a * chi x + b * chi (x-1) = D := by
  unfold ordinary
  constructor
  · intro h
    obtain ⟨l,_,hc⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hs,hC⟩ := Finset.mem_powersetCard.mp hc
    exact ⟨hC,collinear_lift hs⟩
  · rintro ⟨hC,a,b,D,hn,hl⟩
    obtain ⟨l,hs⟩ := collinear_cover hC hn hl
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_powersetCard.mpr ⟨hs,hC⟩⟩

theorem ordinary_unique {C : Finset K} {l r : Fin 8}
    (hl : C ∈ (Palette.fibre l).powersetCard 4) (hr : C ∈ (Palette.fibre r).powersetCard 4) :
    l = r := by
  obtain ⟨sl,hC⟩ := Finset.mem_powersetCard.mp hl
  have sr := (Finset.mem_powersetCard.mp hr).1
  obtain ⟨x,hx,y,hy,ne⟩ := two_colours hC
  by_contra h
  exact ne (Palette.independent l r h (shade x) (shade y)
    (fibre_mem.mp (sl hx)) (fibre_mem.mp (sr hx)) (fibre_mem.mp (sl hy)) (fibre_mem.mp (sr hy)))

theorem ordinary_size : ordinary.card = 28 := by
  have hd : ((Finset.univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint
      (fun l => (Palette.fibre l).powersetCard 4) := by
    intro l _ r _ h
    exact Finset.disjoint_left.mpr fun _ hl hr => h (ordinary_unique hl hr)
  unfold ordinary
  rw [Finset.card_biUnion hd]
  simp only [Finset.card_powersetCard,fibre_size]
  have sum8 (f : Fin 8 → ℕ) :
      ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
    simp [Fin.sum_univ_succ]
  rw [sum8]
  decide

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
