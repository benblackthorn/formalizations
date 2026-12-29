module

public import Cyc22ReverseMirrorBeam
public import Cyc22RestCoordinates

/-! Use the actual unordered minority pair; no preferred orientation or phase is imposed. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem normalize_pair {D : Keys} (hd : D.card = 2) :
    ∃ m n : F, n ≠ 0 ∧ pulled m n D = tips := by
  obtain ⟨x,y,hxy,rfl⟩ := TwoDouble.two_points hd
  have ht : (2 : F) ≠ 0 := by decide
  let m := (x+y)/2
  let n := (x-y)/2
  have hn : n ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxy) ht
  have he : m+n*1 = x := by unfold m n; field_simp; ring
  have hf : m+n*(-1) = y := by unfold m n; field_simp; ring
  have hi := (chart_bijective m hn).injective
  refine ⟨m,n,hn,?_⟩
  ext e
  have hx : m+n*e = x ↔ e = 1 := by rw [← he]; exact hi.eq_iff
  have hy : m+n*e = y ↔ e = -1 := by rw [← hf]; exact hi.eq_iff
  simp only [pulled,tips,SixField.normD,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,
    Finset.mem_singleton,hx,hy]

theorem eight_iff {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b m n : F} (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0)
    (hn : n ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = rowFour)
    (hC : (keys V u).card = 8) (hD : pulled m n (keys V v) = tips) :
    0 < loss q (sites (U,V)) ↔ (pulled m n (keys V u))ᶜ = visible := by
  rw [quotient_chart (m := m) hr hc hb hn z,hy,hD]
  have he : ((pulled m n (keys V u))ᶜ).card = 3 := by
    rw [Finset.card_compl,pulled_card m _ hn,hC]
    simp [ZMod.card]
  constructor
  · rintro ⟨w,h⟩
    exact forced_triple h (mul_ne_zero hb hn) he
  intro hm
  rw [hm]
  exact ⟨beam q (b*n),beam_weight q (b*n)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
