module

public import Cyc22CapChannels
public import Cyc22DigitsLabelCentralChannels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal} {y z : F}

/-- Channel solution with a nontrivial two-wave expression on the second side. -/
structure TwoTerms (q : C22ProjectiveRoot) (X C D : Keys) (h y z : F)
    (A B : Signal) (b c : ℂ) : Prop where
  channels : ChannelsAt q X {y,z} C D A B
  active : ¬(b = 0 ∧ c = 0)
  wave : ∀ r : F, ft q B r =
    capWave q ((r-h)*y) * b + capWave q ((r-h)*z) * c

/-- The two coefficients have the physical phases at the chosen
centre. They are not an arbitrary null vector for the small grid. -/
theorem coefficients (w : ChannelsAt q X {y,z} C D A B) (h : F)
    (hx : X.card = 8) (hcover : 8 ≤ (C ∪ D).card) (hyz : y ≠ z) :
    TwoTerms q X C D h y z A B (B y * capWave q (h*y)) (B z * capWave q (h*z)) := by
  refine ⟨w,?_,?_⟩
  · rintro ⟨h₀,h₁⟩
    have hb : B = 0 := by
      funext i
      change B i = 0
      by_contra hn
      rcases Finset.mem_insert.mp (w.right i hn) with he|he
      · rw [he] at hn
        exact mul_ne_zero hn (capWave_ne _ _) h₀
      · rw [Finset.mem_singleton.mp he] at hn
        exact mul_ne_zero hn (capWave_ne _ _) h₁
    have hsize : max X.card ({y,z} : Keys).card ≤ (C ∪ D).card := by
      rw [hx,Finset.card_pair hyz]
      omega
    exact w.nontrivial (zero_if_one_slice w.left w.right w.plus w.minus hsize (.inr hb))
  · intro r
    have he (t : F) : B t * capWave q (r*t) =
        capWave q ((r-h)*t) * (B t * capWave q (h*t)) := by
      rw [mul_left_comm,← capWave_add,show (r-h)*t+h*t = r*t by ring]
    rw [ft_wave]
    calc
      _ = ∑ i ∈ ({y,z} : Keys), B i * capWave q (r*i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hn => ?_
        have hz : B i = 0 := not_ne_iff.mp fun hh => hn (w.right i hh)
        rw [hz,zero_mul]
      _ = _ := by rw [Finset.sum_pair hyz,he y,he z]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
