module

public import Cyc22DigitsLabelCentralFlatJetConvolution
import Cyc22DigitsLabelCentralFlatQuadLowPrice
public import Cyc22PaleySevenFiveMoments

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

open CentralFold CentralFold.TripleJets CentralFold.QuadJets.Unwind

/-- A single integer row represents both its complex evaluation and
all the stated moments. The character scaling g remains explicit. -/
abbrev Represents (q : C22ProjectiveRoot) (g : F) (z : ℂ) (v : Pulse) : Prop :=
  ∃ a : CoeffRow, priceAt q 1 a = z ∧ ∀ n : ℕ, n ≤ 6 → sample a n = g^n * v.read n

namespace Represents

variable {q : C22ProjectiveRoot} {g : F} {x y : ℂ} {v w : Pulse}

theorem zero (q : C22ProjectiveRoot) (g : F) : Represents q g 0 0 := by
  refine ⟨0,map_zero _,?_⟩
  intro n _
  rw [sample,map_zero,Pulse.zero,mul_zero]

theorem add (a : Represents q g x v) (b : Represents q g y w) :
    Represents q g (x+y) (v+w) := by
  obtain ⟨r,hr,h⟩ := a
  obtain ⟨s,hs,k⟩ := b
  refine ⟨r+s,by rw [map_add,hr,hs],?_⟩
  intro n hn
  rw [show sample (r+s) n = sample r n + sample s n from map_add (pairWith (fun i : F => i^n)) r s,
    h n hn,k n hn,Pulse.add,mul_add]

theorem sub (a : Represents q g x v) (b : Represents q g y w) :
    Represents q g (x-y) (v-w) := by
  obtain ⟨r,hr,h⟩ := a
  obtain ⟨s,hs,k⟩ := b
  refine ⟨r-s,by rw [map_sub,hr,hs],?_⟩
  intro n hn
  rw [show sample (r-s) n = sample r n - sample s n from map_sub (pairWith (fun i : F => i^n)) r s,
    h n hn,k n hn,Pulse.sub,mul_sub]

theorem neg (a : Represents q g x v) : Represents q g (-x) (-v) := by
  obtain ⟨r,hr,h⟩ := a
  refine ⟨-r,by rw [map_neg,hr],?_⟩
  intro n hn
  rw [show sample (-r) n = -sample r n from map_neg (pairWith (fun i : F => i^n)) r,
    h n hn,Pulse.neg,mul_neg]

theorem mul (a : Represents q g x v) (b : Represents q g y w) :
    Represents q g (x*y) (v*w) := by
  obtain ⟨r,hr,h⟩ := a
  obtain ⟨s,hs,k⟩ := b
  refine ⟨conv r s,by rw [price_conv,hr,hs],?_⟩
  intro n hn
  rw [sample_conv,Pulse.mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [h i (by omega),k (n-i) (by omega)]
  have e : g^i * g^(n-i) = g^n := by rw [← pow_add,Nat.add_sub_of_le hle]
  linear_combination v.read i * w.read (n-i) * (n.choose i : F) * e

theorem lost (a : Represents q g x v) (hg : g ≠ 0) (hz : x = 0)
    (n : ℕ) (hn : n ≤ 6) : v.read n = 0 := by
  obtain ⟨r,hr,h⟩ := a
  have ho : sample r n = 0 := by
    rw [← jet_eval r (by omega : n ≤ 10),jet_annul (hr.trans hz) (by omega),zero_mul]
  exact (mul_eq_zero.mp ((h n hn).symm.trans ho)).resolve_left (pow_ne_zero _ hg)

end Represents

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
