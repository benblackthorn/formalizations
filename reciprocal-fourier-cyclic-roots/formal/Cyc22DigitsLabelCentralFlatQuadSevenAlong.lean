module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurGate

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- Agreement at each of the seven normalized degrees. -/
abbrev Along (p : Series) (g : ℕ → F) := ∀ n, n ≤ 6 → p.coeff n = g n

theorem Along.packet (g : ℕ → F) : Along (Exterior.packet g) g :=
  fun _ hn => packet_get g hn

theorem Along.times {p r : Series} {g h : ℕ → F} (hp : Along p g) (hr : Along r h) :
    Along (p*r) (Sixth.times g h) := by
  intro n hn
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [hp i (by omega),hr (n-i) (by omega)]

/-- Equal prices have equal relative coefficients under the original
integral encoding. No division inside F₁₁ by the prime occurs. -/
theorem Enc.compare {q : C22ProjectiveRoot} {w : ℂ} {p r : Series}
    (hp : Enc q w p) (hr : Enc q w r) {n : ℕ} (hn : n ≤ 6) :
    p.coeff n = r.coeff n := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hr
  have hz : priceAt q 1 (a-b) = 0 := by rw [map_sub,ha,hb,sub_self]
  have he := Unwind.jet_annul hz (by omega : n < 10)
  rw [Unwind.jet_sub,ea _ hn,eb _ hn] at he
  exact sub_eq_zero.mp he

theorem both_phases (q : C22ProjectiveRoot) (a b : F) :
    Along (exponential a * exponential b) (Sixth.phase (a+b)) := by
  have he := (Enc.wave q a).mul (Enc.wave q b)
  rw [← capWave_add] at he
  intro n hn
  exact (he.compare (Enc.wave q (a+b)) hn).trans (packet_get (Sixth.phase (a+b)) hn)

/-- Ordered phase and Schur factors with the two fixed sums removed.
The second character is negative before taking the product. -/
abbrev polish (Y T D J : Keys) (x z : Row F) :=
  (exponential ((mass x-Low.total (J \ D)) * average Y) *
    exponential ((mass z-Low.total (D \ J)) * (-average T))) *
  (packet (schur (dataAt Y) (datum x)) * packet (schur (dataAt T).reverse (datum z)))

variable {Y T D J : Keys} {y t : Quartet}

theorem rephased_pair (f : Frame Y T D J)
    (iy : Indexed (slots y) Y) (it : Indexed (slots t) T) (x z : Row F) :
    rephased y (Low.total (J \ D)) x *
      rephased (opposite t) (Low.total (D \ J)) z =
      Polynomial.C (vand x * vand z) * polish Y T D J x z := by
  simp only [rephased,balanced,opposite_slots,mean_neg,datum_neg,
    iy.mean_eq f.y,it.mean_eq f.t,iy.datum_eq f.y,it.datum_eq f.t,polish,map_mul]
  ring

theorem stripe_constant (D J : Keys) (x : F) :
    stripeSeries D J x = Polynomial.C (mark D J x) := by
  by_cases h : x ∈ Low.nodes D J <;> simp [stripeSeries,mark,h]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
