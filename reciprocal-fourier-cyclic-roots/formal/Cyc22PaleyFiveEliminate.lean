module

public import Cyc22PaleyFiveExclusion

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Alternating determinant of the three reverse-wave rows. -/
@[expose] def fiveD (q : C22ProjectiveRoot) (a b c x y z : F) : ℂ :=
  altDet (reverseStep q x a) (reverseStep q x b) (reverseStep q x c)
    (reverseStep q y a) (reverseStep q y b) (reverseStep q y c)
    (reverseStep q z a) (reverseStep q z b) (reverseStep q z c)

variable {q : C22ProjectiveRoot} {l x y u v a b c : F} {α β γ δ : ℂ}

theorem five_linear (q : C22ProjectiveRoot) (a b c x y u v : F) (α β γ : ℂ) :
    reverseLine q a b c α β γ x * fiveD q a b c y u v -
    reverseLine q a b c α β γ y * fiveD q a b c x u v +
    reverseLine q a b c α β γ u * fiveD q a b c x y v -
    reverseLine q a b c α β γ v * fiveD q a b c x y u = 0 := by
  unfold reverseLine fiveD altDet
  ring

theorem five_expand (q : C22ProjectiveRoot) (l x y u v a b c : F) :
    fivePatch (capWave q) l x y u v a b c =
      (capWave q (l*x)-1) * fiveD q a b c y u v -
      (capWave q (l*y)-1) * fiveD q a b c x u v -
      (capWave q (l*u)+1) * fiveD q a b c x y v +
      (capWave q (l*v)+1) * fiveD q a b c x y u := by
  simp only [fivePatch,alt_phase,fiveD,capWave_zero]
  ring

theorem five_eliminate (hn : δ ≠ 0)
    (hx : reverseLine q a b c α β γ x = -δ*(capWave q (l*x)-1))
    (hy : reverseLine q a b c α β γ y = -δ*(capWave q (l*y)-1))
    (hu : reverseLine q a b c α β γ u = δ*(capWave q (l*u)+1))
    (hv : reverseLine q a b c α β γ v = δ*(capWave q (l*v)+1)) :
    fivePatch (capWave q) l x y u v a b c = 0 := by
  have h := five_linear q a b c x y u v α β γ
  rw [hx,hy,hu,hv] at h
  apply mul_left_cancel₀ hn
  rw [five_expand,mul_zero,← neg_zero,← h]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
