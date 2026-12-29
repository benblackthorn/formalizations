module

public import Cyc22BandEightConstantColumnsMean

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantColumns

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (level level_iff level_size different)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (opp opp_ne)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (material slices fork)

/-- Parity, center and sign bit for a constant column family. -/
abbrev Tag := Fin 2 × K × Fin 2

/-- Integer sign chosen by a two-valued index. -/
@[expose] def mark (j : Fin 2) : K := if j = 0 then 1 else -1

theorem sign (j : Fin 2) : mark j = 1 ∨ mark j = -1 := by
  unfold mark
  split <;> simp

theorem opposite_sign (j : Fin 2) : -mark j = 1 ∨ -mark j = -1 := by
  rcases sign j with h | h <;> simp [h]

theorem sign_injective : Function.Injective mark := by
  intro i j h
  unfold mark at h
  have hn := different (one_ne_zero : (1 : K) ≠ 0)
  split at h <;> split at h
  · omega
  · exact (hn h).elim
  · exact (hn h.symm).elim
  · omega

theorem sign_onto {s : K} (hs : s=1 ∨ s= -1) : ∃ j : Fin 2, mark j = s := by
  rcases hs with rfl | rfl
  · exact ⟨0,by simp [mark]⟩
  · exact ⟨1,by simp [mark]⟩

/-- Full level set for the sign specified by the column tag. -/
@[expose] def long (p : Tag) : Finset K := level p.2.1 (mark p.2.2)
/-- Opposite level set supplying the shorter column block. -/
@[expose] def pool (p : Tag) : Finset K := level p.2.1 (-mark p.2.2)
/-- Three-element subsets of the opposite level set. -/
@[expose] def choices (p : Tag) : Finset (Finset K) := Finset.powersetCard 3 (pool p)

theorem long_card (p : Tag) : (long p).card = 5 := level_size _ (sign _)

theorem pool_card (p : Tag) : (pool p).card = 5 := level_size _ (opposite_sign _)

theorem apart (p : Tag) : Disjoint (long p) (pool p) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  have hn : mark p.2.2 ≠ 0 := by
    rcases sign p.2.2 with h | h <;> simp [h]
  rw [long,level_iff] at hx
  rw [pool,level_iff] at hy
  exact different hn (hx.symm.trans hy)

theorem choice_iff {p : Tag} {N : Finset K} :
    N ∈ choices p ↔ N ⊆ pool p ∧ N.card = 3 :=
  Finset.mem_powersetCard

theorem choices_card (p : Tag) : (choices p).card = 10 := by
  rw [choices,Finset.card_powersetCard,pool_card]
  decide

/-- Column mask combining the full level with a chosen triple. -/
@[expose] def column (p : Tag) (N : Finset K) : Shore :=
  material fun i => if i = p.1 then long p else N

theorem read_long (p : Tag) (N : Finset K) :
    keys (column p N) p.1 = long p := by rw [column,slices,ite_eq_left rfl]

theorem read_short (p : Tag) (N : Finset K) :
    keys (column p N) (opp p.1) = N := by rw [column,slices,ite_eq_right (opp_ne p.1)]

theorem fix_injective (p : Tag) : Function.Injective (column p) := by
  intro N M e
  exact (read_short p N).symm.trans
    ((congrArg (fun V => keys V (opp p.1)) e).trans (read_short p M))

theorem tag_inverse {p q : Tag} {N M : Finset K} (hm : M ∈ choices q)
    (e : column p N = column q M) : p = q := by
  have hb : p.1 = q.1 := by
    rcases fork p.1 q.1 with h | h
    · exact h
    · have hp : (keys (column p N) p.1).card = 5 := by rw [read_long,long_card]
      rw [e,h,read_short,(choice_iff.mp hm).2] at hp
      omega
  have h : long p = long q := by rw [← read_long p N,e,hb,read_long]
  obtain ⟨ha,hs⟩ := class_inverse (sign p.2.2) (sign q.2.2) h
  exact Prod.ext hb (Prod.ext ha (sign_injective hs))

end ConstantColumns
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
