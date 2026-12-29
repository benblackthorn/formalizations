module

public import Cyc22TwelveEightFrame

/-! The exact even-positive and odd-negative signs off the original missing key. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- The parity of the unique column at residue v+h. The missing frequency contributes zero. -/
@[expose] def shade (V : Shore) (h v : F) : ℚ :=
  if v = 0 then 0 else if v + h ∈ keys V 0 then 1 else -1

theorem shade_zero (V : Shore) (h : F) : shade V h 0 = 0 := by simp [shade]

theorem shade_sign (V : Shore) (h : F) {v : F} (hv : v ≠ 0) :
    shade V h v = 1 ∨ shade V h v = -1 := by
  rw [shade, ite_eq_right hv]
  split <;> simp

theorem shade_ne (V : Shore) (h : F) {v : F} (hv : v ≠ 0) : shade V h v ≠ 0 := by
  rcases shade_sign V h hv with e | e <;> rw [e] <;> decide

variable {U V : Shore} {X : Keys} {t h v : F}

theorem Frame.cover (fr : Frame U V X t h) (hv : v ≠ 0) :
    v + h ∈ keys V 0 ∨ v + h ∈ keys V 1 := by
  rw [← Finset.mem_union, fr.used, Finset.mem_compl, Finset.mem_singleton]
  exact fun e => hv (add_right_cancel (e.trans (zero_add h).symm))

theorem positive_iff (V : Shore) (h : F) (hv : v ≠ 0) :
    shade V h v = 1 ↔ v + h ∈ keys V 0 := by
  rw [shade, ite_eq_right hv]
  by_cases p : v + h ∈ keys V 0
  · simp [p]
  · rw [ite_eq_right p]
    exact ⟨fun e => ((by decide : (-1 : ℚ) ≠ 1) e).elim, fun e => (p e).elim⟩

theorem Frame.negative_iff (fr : Frame U V X t h) (hv : v ≠ 0) :
    shade V h v = -1 ↔ v + h ∈ keys V 1 := by
  rw [shade, ite_eq_right hv]
  rcases fr.cover hv with e | e
  · have n := Finset.disjoint_left.mp fr.separate e
    rw [ite_eq_left e]
    exact ⟨fun t => ((by decide : (1 : ℚ) ≠ -1) t).elim, fun t => (n t).elim⟩
  · have n : v + h ∉ keys V 0 := fun a => Finset.disjoint_left.mp fr.separate a e
    simp [e, n]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
