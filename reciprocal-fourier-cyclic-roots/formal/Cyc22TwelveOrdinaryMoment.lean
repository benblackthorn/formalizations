module

public import Cyc22TwelveOrdinaryCount
public import Cyc22TwelveSingleDelta
public import Cyc22TwelveSingleFlip

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

theorem ordinary_moment (q : C22ProjectiveRoot) {s : K → ℂ} {a : ℂ}
    (hs : ∀ v, v ≠ 0 → s v = a * chi v) (x : K) :
    moment q s x = (a * tau q) * chi x := by
  have h (v : K) (hv : v ≠ 0) :
      s v = a * chi v + (if v = 1 then (0:ℂ) else 0) := by
    simp [hs v hv]
  rw [delta q (f:=chi) (t:=1) one_ne_zero a 0 h,chi_zero,chi_dual]
  ring

theorem ordinary_iff (q : C22ProjectiveRoot) {C : Finset K} {s : K → ℂ} {a : ℂ}
    (hC : C.card = 4) (ha : a = 1 ∨ a = -1)
    (hs : ∀ v, v ≠ 0 → s v = a * chi v) :
    Four q C s ↔ C ∈ ordinary := by
  have hm : a * tau q ≠ 0 := mul_ne_zero (sign_nonzero ha) (tau_ne q)
  rw [ordinary_mem]
  constructor
  · rintro ⟨A,B,D,hn,h⟩
    refine ⟨hC,A*(a*tau q),B*(a*tau q),D,?_,?_⟩
    · exact hn.imp (fun hA => mul_ne_zero hA hm) (fun hB => mul_ne_zero hB hm)
    · intro x hx
      simpa only [ordinary_moment q hs,mul_assoc] using h x hx
  · rintro ⟨_,A,B,D,hn,h⟩
    refine ⟨A,B,(a*tau q)*D,hn,?_⟩
    intro x hx
    rw [ordinary_moment q hs,ordinary_moment q hs,← h x hx]
    ring

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
