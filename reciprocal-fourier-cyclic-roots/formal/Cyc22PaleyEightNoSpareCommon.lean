module

public import Cyc22PaleyEightNoSparePhysical

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {k t z : F}

theorem shared_zero (w : ChannelsAt q X Y C D A B) (h : z ∈ C ∩ D) :
    ft q B z = 0 := by
  obtain ⟨hc,hd⟩ := Finset.mem_inter.mp h
  have a := w.plus z hc
  have b := w.minus z hd
  rw [ft_add,Pi.add_apply] at a
  rw [ft_sub,Pi.sub_apply] at b
  linear_combination a / 2 - b / 2

theorem two_at (q : C22ProjectiveRoot) (h : Within {t,k} B)
    (e : t ≠ k) (x : F) :
    ft q B x = B t * capWave q (x*t) + B k * capWave q (x*k) := by
  rw [ft_wave]
  have p : (∑ u, B u * capWave q (x*u)) = ∑ u ∈ ({t,k} : Keys), B u * capWave q (x*u) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have b : B u = 0 := Classical.byContradiction fun m => hu (h u m)
    rw [b,zero_mul]
  rw [p,Finset.sum_insert (by simpa using e),Finset.sum_singleton]

theorem shared_ratio (h : Within {t,k} B) (e : t ≠ k) (v : ft q B z = 0) :
    B k = -(B t * capWave q (z*t-z*k)) := by
  rw [two_at q h e] at v
  apply mul_right_cancel₀ (capWave_ne q (z*k))
  rw [neg_mul,mul_assoc,← capWave_add,sub_add_cancel]
  linear_combination v

/-- The common column fixes the relative coefficient, not merely its
modulus. In particular the difference below has trivial-character
mass zero, even at a column where the two powers coincide. -/
theorem shared_price (h : Within {t,k} B) (e : t ≠ k) (v : ft q B z = 0) (x : F) :
    Cost q (2*B t) (2*ft q B x) := by
  obtain ⟨a,ha,hm⟩ := (integral_wave q (x*t)).sub (integral_wave q (z*t-z*k+x*k))
  refine ⟨a,by simpa using hm,?_⟩
  rw [two_at q h e,shared_ratio h e v,ha,capWave_add q (z*t-z*k) (x*k)]
  ring

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
