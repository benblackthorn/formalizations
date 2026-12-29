module

public import Cyc22PaleyReverseTranslate

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable (s x y z a b c : F)

theorem alt_shift_six : altPatch (fun t => t^6) s x y z a b c =
    altPatch (fun t => t^6) 0 x y z a b c := by
  rw [alt_translate,translate_six]
  simp only [alt_sum,alt_scale,alt_zero,alt_one,alt_two,alt_three,alt_four,alt_five,
    mul_zero,zero_add]

theorem alt_shift_seven : altPatch (fun t => t^7) s x y z a b c =
    7*s * altPatch (fun t => t^6) 0 x y z a b c +
      altPatch (fun t => t^7) 0 x y z a b c := by
  rw [alt_translate,translate_seven]
  simp only [alt_sum,alt_scale,alt_zero,alt_one,alt_two,alt_three,alt_four,alt_five,
    mul_zero,zero_add]

theorem alt_shift_eight : altPatch (fun t => t^8) s x y z a b c =
    28*s^2 * altPatch (fun t => t^6) 0 x y z a b c +
      8*s * altPatch (fun t => t^7) 0 x y z a b c +
      altPatch (fun t => t^8) 0 x y z a b c := by
  rw [alt_translate,translate_eight]
  simp only [alt_sum,alt_scale,alt_zero,alt_one,alt_two,alt_three,alt_four,alt_five,
    mul_zero,zero_add]

/-- Scaled Vandermonde factors of the two triples of directions. -/
@[expose] def reverseFactor (h k r a b c : F) : F :=
  60*(k-h)*(r-h)*(r-k)*a*b*c*(b-a)*(c-a)*(c-b)

theorem reverse_factor_ne {X Y : Keys} {h k r a b c : F} (g : TripleGap X Y h k r)
    (u : ReverseAxes a b c) : reverseFactor h k r a b c ≠ 0 := by
  have hn : (60 : F) ≠ 0 := by decide
  simp only [reverseFactor,ne_eq,mul_eq_zero,sub_eq_zero,not_or]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn,g.hk.symm⟩,g.hr.symm⟩,g.kr.symm⟩,u.nz₁⟩,u.nz₂⟩,u.nz₃⟩,
    u.ab.symm⟩,u.ac.symm⟩,u.bc.symm⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
