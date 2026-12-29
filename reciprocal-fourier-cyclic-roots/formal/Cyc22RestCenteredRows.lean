module

public import Cyc22RestScaleRows

/-! The same oriented nonzero scale identifies both centered shores. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet

attribute [local instance] primeFact

variable {a b : F} {U V : Keys} (m : Measured a b U V)

theorem centered_read {S T : Keys} {d : F} (hd : d ≠ 0)
    (hh : ∀ z : F, d*z ∈ S → z ∈ T) (he : T.card = S.card) :
    S = copy 0 d T := by
  refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq ((copy_card T 0 hd).trans he))
  intro x hx
  have hu : d*(x/d) = x := by rw [mul_comm,div_mul_cancel₀ _ hd]
  refine Finset.mem_image.mpr ⟨x/d,hh (x/d) ?_,?_⟩
  · rw [hu]
    exact hx
  · exact (zero_add _).trans hu

theorem Measured.scale_small {d : F} (hd : d ≠ 0) (hy : m.y₂ = -d^2) :
    V = copy 0 d less := by
  refine centered_read hd ?_ (less_size.trans m.three.symm)
  intro z hz
  have he := m.small (d*z) hz
  rw [hy,m.cubic_constant] at he
  have hh : d^3*(z*(z-1)*(z+1)) = 0 := by linear_combination he
  have ht := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hd)
  simpa only [less,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,
    sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc] using ht

include m in
theorem Measured.centered_rows :
    ∃ d : F, d ≠ 0 ∧ U = copy 0 d more ∧ V = copy 0 d less := by
  obtain ⟨c,_,hc,hy⟩ := m.little_scale
  obtain ⟨r,w,j,hh⟩ := m.scale_main hc hy
  obtain ⟨d,hd,he,hg⟩ := choose_orientation m.six hc hh
  exact ⟨d,hd,centered_read hd hg (more_size.trans m.six.symm),
    m.scale_small hd (by rw [he,hy])⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
