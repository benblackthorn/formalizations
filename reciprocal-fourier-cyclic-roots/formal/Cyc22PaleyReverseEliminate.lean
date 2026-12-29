module

public import Cyc22PaleyReverseOrigin
public import Cyc22PaleyReversePatch
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
variable {h k r t a b c : F} {α β γ : ℂ}

theorem reverse_eliminate {L : Signal}
    (hl : ∀ i, reverseLine q a b c α β γ (i-h) = reverseRaw q L t i)
    (hk : reverseRaw q L t k = 0) (hr : reverseRaw q L t r = 0) (i s : F) :
    α * altPatch (capWave q) s (k-h) (r-h) (i-h) a b c =
      (reverseStep q (k-h) b * reverseStep q (r-h) c -
        reverseStep q (k-h) c * reverseStep q (r-h) b) *
      (reverseRaw q L t i * capWave q s) := by
  rw [alt_phase,← mul_assoc,alt_expand α β γ]
  unfold reverseLine at hl
  rw [hl k,hl r,hl i,hk,hr]
  ring

/-- Vanishing signed sums of the alternating character differences. -/
abbrev ReverseEquations (q : C22ProjectiveRoot) (X Y D : Keys)
    (h k r t a b c : F) : Prop :=
  ∀ d ∈ D, signSum X Y
    (fun i => altPatch (capWave q) ((d-t)*i) (k-h) (r-h) (i-h) a b c) = 0

theorem reverse_signed (v : ChannelsAt q X Y C D A B) (ha : Disjoint X Y)
    (hn : α ≠ 0) (hl : ∀ i, reverseLine q a b c α β γ (i-h) = reverseRaw q (A+B) t i)
    (hk : k ∉ X ∪ Y) (hr : r ∉ X ∪ Y) : ReverseEquations q X Y D h k r t a b c := by
  intro d hd
  apply mul_left_cancel₀ hn
  have he := reverse_eliminate hl (reverse_hole v t hk) (reverse_hole v t hr)
  let m := reverseStep q (k-h) b * reverseStep q (r-h) c -
    reverseStep q (k-h) c * reverseStep q (r-h) b
  rw [mul_zero]
  calc
    _ = m * signSum X Y (fun i => reverseRaw q (A+B) t i * capWave q ((d-t)*i)) := by
      simp only [signSum,mul_sub,Finset.mul_sum,he,m]
    _ = 0 := by rw [reverse_negative ha v t hd,mul_zero]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
