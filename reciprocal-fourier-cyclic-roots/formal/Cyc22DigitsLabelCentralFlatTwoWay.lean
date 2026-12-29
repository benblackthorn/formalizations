module

public import Cyc22DigitsLabelCentralFlatGenerate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Sides TwoTerms FullPair attach_full)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X C D : Keys}
variable {A B : Signal} {h a y z : F}

/-- The two coefficients have the physical phases at the chosen
centre. They are not an arbitrary null vector for the small grid. -/
theorem active_tones (w : ChannelsAt q X {y,z} C D A B) (h : F)
    (hcover : C ∪ D = Finset.univ) (hyz : y ≠ z) :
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
      rw [hcover,Finset.card_univ,ZMod.card,Finset.card_pair hyz]
      have hx := key_bound X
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

theorem channels_pair (p : Transversal C D h a) (hyz : y ≠ z) :
    (∃ A B, ChannelsAt q X {y,z} C D A B) ↔ FullPair q a Xᶜ y z := by
  constructor
  · rintro ⟨A,B,w⟩
    exact attach_full (active_tones w h p.full hyz) p.paint p.full p.central
  · rintro ⟨u,v,hn,he⟩
    exact ⟨_,_,generate p hyz hn he⟩

/-- Exact conditional rank test on the same physical square.
The forward path extracts the two scaled physical coefficients.
The reverse path synthesizes both complete words and uses the cap. -/
theorem grid_iff (hu : U.card = 11) (hv : V.card = 11) (hf : Fits (U,V))
    (hX : Sides U X {y,z}) (hC : Sides V C D)
    (p : Transversal C D h a) (hyz : y ≠ z) :
    (c22OrderedFourierMinor q U V).rank = 10 ↔ FullPair q a Xᶜ y z :=
  (channels_iff hu hv hf hX hC).trans (channels_pair p hyz)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
