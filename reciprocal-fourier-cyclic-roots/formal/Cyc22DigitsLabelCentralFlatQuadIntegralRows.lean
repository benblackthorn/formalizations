module

public import Cyc22DigitsLabelCentralFlatQuadFrameShift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Four point masses at the scaled quartet positions with the given weights. -/
abbrev lineRow (y : Quartet) (l : Four ℤ) (s : F) : CoeffRow :=
  multiple l.1 (spot (s*y.1)) +
  multiple (l.2 0) (spot (s*y.2 0)) +
  multiple (l.2 1) (spot (s*y.2 1)) +
  multiple (l.2 2) (spot (s*y.2 2))

theorem line_price (q : C22ProjectiveRoot) (y : Quartet) (l : Four ℤ) (s : F) :
    priceAt q 1 (lineRow y l s) = evaluate4 q y l s := by
  simp only [lineRow,map_add,price_multiple,evaluate4,wave4,wave,act,embed3]
  simp only [priceAt,pair_spot,one_mul]
  ring

/-- Power moment of a quartet weighted by an integer word. -/
abbrev measure4 (y : Quartet) (l : Four ℤ) (n : ℕ) : F :=
  (l.1 : F)*y.1^n +
  (l.2 0 : F)*(y.2 0)^n +
  (l.2 1 : F)*(y.2 1)^n +
  (l.2 2 : F)*(y.2 2)^n

theorem line_jet (y : Quartet) (l : Four ℤ) (s : F) (n : ℕ) :
    jet (lineRow y l s) n = (measure4 y l n / (n.factorial : F))*s^n := by
  simp only [lineRow,jet_add,jet_scale,jet_spot]
  simp only [mul_pow,measure4,div_eq_mul_inv]
  ring

/-- Zero mass and factorial moment normalization through degree three. -/
abbrev FilterWord (y : Quartet) (l : Four ℤ) (i : ℕ) :=
  mass4 l = 0 ∧ ∀ n : ℕ, n ≤ 3 →
    measure4 y l n = if n = i then (i.factorial : F) else 0

/-- Three word filters isolating degrees one, two and three. -/
abbrev FilterRows (y : Quartet) (L : TestRows) :=
  ∀ i : Fin 3, FilterWord y (L i) (i.val+1)

theorem FilterRows.flat {L : TestRows} (h : FilterRows y L) : FlatRows L := fun i => (h i).1

theorem line_order (hi : i ≤ 3) (h : FilterWord y l i) (s : F) :
    OrderAtLeast (lineRow y l s) i := by
  intro j hj
  rw [line_jet,h.2 _ (hj.le.trans hi),ite_eq_right hj.ne,zero_div,zero_mul]

/-- Line coefficient row after the specified number of reductions. -/
abbrev focus (y : Quartet) (l : Four ℤ) (i : ℕ) (s : F) :=
  peelN i (lineRow y l s)

theorem focus_price (q : C22ProjectiveRoot) (hi : i ≤ 3) (h : FilterWord y l i) (s : F) :
    priceAt q 1 (focus y l i s) = turn q ^ i * evaluate4 q y l s := by
  rw [focus,peelN_price q (line_order hi h s) (by omega),line_price]

theorem focus_jet (q : C22ProjectiveRoot) (hi : i ≤ 3) (h : FilterWord y l i) (s : F)
    (hn : n ≤ 3) :
    jet (focus y l i s) n = (measure4 y l (i+n) / ((i+n).factorial : F))*s^(i+n) := by
  rw [focus,peelN_jet q (line_order hi h s) (show i+n < 10 by omega),line_jet]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
