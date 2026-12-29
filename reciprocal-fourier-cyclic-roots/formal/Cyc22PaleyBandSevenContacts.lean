module

public import Cyc22PaleyBandSevenBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

variable {q : C22ProjectiveRoot} {T p : Masks} {m n : ℕ}

/-- Forward and reverse incidence use the very same (T,p). Rows are
removed in passing T→p, columns restored; the complement is not taken twice. -/
theorem linked (hm : m ≤ 7) (hn : 7 ≤ n) :
    (T ∈ positiveSites q 7 7 ∧
      p ∈ ((children m n T).filter (Below (base q T)))) ↔
    (T ∈ faces 7 p ∧ p ∈ positiveSites q m n) := by
  constructor
  · rintro ⟨hT,hp⟩
    obtain ⟨hc,h⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,hb⟩ := mem_children.mp hc
    exact ⟨mem_faces.mpr ⟨(Finset.mem_filter.mp hT).1,hb⟩,(interval hT hb hs).mpr h⟩
  · rintro ⟨ht,hp⟩
    have hT := lift_face hm hn hp ht
    have hb := (mem_faces.mp ht).2
    have hs := (Finset.mem_filter.mp hp).1
    exact ⟨hT,Finset.mem_filter.mpr ⟨mem_children.mpr ⟨hs,hb⟩,(interval hT hb hs).mp hp⟩⟩

/-- Count contacts of any rectangular shape straddling seven. Every
extension is labelled; no division by an orbit or stabilizer appears. -/
theorem contacts (q : C22ProjectiveRoot) (hm : m ≤ 7) (hn : 7 ≤ n) :
    (∑ T ∈ positiveSites q 7 7, (ways m n 7 (base q T) : ℤ)) =
      (multiplicity m n 7 : ℤ) * (positiveSites q m n).card := by
  calc
    _ = ∑ T ∈ positiveSites q 7 7,
        ∑ _p ∈ ((children m n T).filter (Below (base q T))), (1 : ℤ) := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have ht := (Finset.mem_filter.mp hT).1
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,interval_card hm hn ht (base_below q T)]
    _ = ∑ p ∈ positiveSites q m n, ∑ _T ∈ faces 7 p, (1 : ℤ) := by
      refine Finset.sum_comm' (s := positiveSites q 7 7)
        (t := fun T => (children m n T).filter (Below (base q T)))
        (t' := positiveSites q m n) (s' := faces 7) (f := fun _T _p => (1 : ℤ)) ?_
      exact fun _ _ => linked hm hn
    _ = ∑ _p ∈ positiveSites q m n, (multiplicity m n 7 : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,card_faces (Finset.mem_filter.mp hp).1 hm hn]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
