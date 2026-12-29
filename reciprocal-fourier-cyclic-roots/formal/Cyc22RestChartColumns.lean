module

public import Cyc22RestBright

/-! Recover the full signed support without identifying the shared pair prematurely. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

theorem read_cut {C D P : Keys} {k l a b : F}
    (hp : C \ D = copy k l P) (he : C ∩ D = {k+l*a,k+l*b}) :
    C = copy k l (insert a (insert b P)) := by
  have hh : C = insert (k+l*a) (insert (k+l*b) (C \ D)) := by
    rw [show insert (k+l*a) (insert (k+l*b) (C \ D)) =
      ({k+l*a,k+l*b} : Keys) ∪ (C \ D) by ext; simp]
    rw [← he]
    ext z
    by_cases hz : z ∈ D <;> simp
  calc
    C = insert (k+l*a) (insert (k+l*b) (C \ D)) := hh
    _ = _ := by rw [hp]; simp only [copy, Finset.image_insert]

theorem avoided {C D : Keys} {k l t : F} (hl : l ≠ 0)
    (hp : C \ D = copy k l pole) (hn : D \ C = copy k l anti)
    (ht : k+l*t ∈ C ∩ D) : t ∉ pole ∪ anti := by
  obtain ⟨hc, hd⟩ := Finset.mem_inter.mp ht
  intro h
  rcases Finset.mem_union.mp h with he | he
  · have hx : k+l*t ∈ C \ D := by rw [hp]; exact (copy_mem k hl t).mpr he
    exact (Finset.mem_sdiff.mp hx).2 hd
  · have hx : k+l*t ∈ D \ C := by rw [hn]; exact (copy_mem k hl t).mpr he
    exact (Finset.mem_sdiff.mp hx).2 hc

theorem chart_columns {q : C22ProjectiveRoot} {p : Masks} (h : Actual q p) (g : Balanced p) :
    ∃ k l a b : F, l ≠ 0 ∧ Good a b ∧ keys p.2 0 = copy k l (bright a b) ∧
      keys p.2 1 = copy k l (shadow a b) := by
  obtain ⟨k, l, hl, hp, hn⟩ := actual_pair h g
  rw [neg_label] at hn
  obtain ⟨x,y,hxy,he⟩ := two_points h.common
  let a := (x-k)/l
  let b := (y-k)/l
  have hm (z : F) : k+l*((z-k)/l) = z := by
    rw [mul_comm l, div_mul_cancel₀ _ hl]; ring
  have ha : k+l*a = x := hm x
  have hb : k+l*b = y := hm y
  rw [← ha, ← hb] at he
  refine ⟨k, l, a, b, hl, ⟨?_, ?_, ?_⟩, read_cut hp he, read_cut hn ?_⟩
  · intro eq
    exact hxy (ha.symm.trans ((congrArg (fun r => k+l*r) eq).trans hb))
  · exact avoided hl hp hn (by rw [he]; simp)
  · exact avoided hl hp hn (by rw [he]; simp)
  · exact (Finset.inter_comm _ _).trans he

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
