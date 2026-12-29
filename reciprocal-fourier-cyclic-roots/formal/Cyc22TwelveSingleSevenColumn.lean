module

public import Cyc22TwelveSingleSevenOrient
public import Cyc22TwelveSingleSevenPartition

/-! Build each original column by the parity of its sign; the hole alone is never given a label. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Row material slices)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open scoped Classical

/-- Requirement that every nonzero residue carry a sign. -/
@[expose] def Polar (s : K → ℂ) : Prop := ∀ v : K, v ≠ 0 → s v = 1 ∨ s v = -1

/-- Column sites selected by the sign word outside the specified hole. -/
@[expose] noncomputable def colOf (o : Row) (z : K) (s : K → ℂ) : Shore :=
  material fun e => Finset.univ.filter fun y => y ≠ z ∧ s (step o.2 * (y-z)) = bit e

theorem mem_col (o : Row) (z : K) (s : K → ℂ) (e : Fin 2) (y : K) :
    y ∈ keys (colOf o z s) e ↔ y ≠ z ∧ s (step o.2 * (y-z)) = bit e := by
  simp only [colOf,slices,Finset.mem_filter,Finset.mem_univ,true_and]

theorem built_column (o : Row) (z : K) {s : K → ℂ} (hs : Polar s) :
    ∃ c : Hole (colOf o z s), c.z = z := by
  refine ⟨⟨z,?_,?_⟩,rfl⟩
  · refine Finset.disjoint_left.mpr ?_
    intro y hy hy'
    have he := ((mem_col o z s 0 y).mp hy).2.symm.trans ((mem_col o z s 1 y).mp hy').2
    rw [bit_zero,bit_one] at he
    norm_num at he
  · intro y
    rw [Finset.mem_union,mem_col,mem_col,bit_zero,bit_one]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hy
      rcases hs _ (mul_ne_zero (step_ne o.2) (sub_ne_zero.mpr hy)) with h|h
      · exact .inl ⟨hy,h⟩
      · exact .inr ⟨hy,h⟩

theorem hole_guard {V : Shore} (c : Hole V) : V.card = 10 ∧ doubles V = 0 := by
  have hd : doubles V = 0 := by
    rw [← key_inter, Finset.disjoint_iff_inter_eq_empty.mp c.apart, Finset.card_empty]
  have hu : keys V 0 ∪ keys V 1 = Finset.univ.erase c.z := by
    ext y
    simp only [c.seen, Finset.mem_erase, Finset.mem_univ, and_true]
  have ht := key_sizes V
  rw [hu,hd,add_zero,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    show Fintype.card K = 11 from ZMod.card 11] at ht
  exact ⟨ht.symm,hd⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
