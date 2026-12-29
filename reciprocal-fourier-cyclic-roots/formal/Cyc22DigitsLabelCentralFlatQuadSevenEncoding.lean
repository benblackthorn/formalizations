module

public import Cyc22PaleyBandSixUpperJet
public import Cyc22DigitsLabelCentralFlatQuadLowPrice
public import Cyc22DigitsLabelCentralFlatQuadSevenChannels
public import Mathlib.Algebra.Polynomial.Coeff

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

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

open Unwind

/-- Polynomial over the residue field used for truncated series. -/
abbrev Series :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSix.Upper.Jet

/-- A price represented by one integer coefficient row. Only its
normalized moments zero through six are prescribed. -/
@[expose] def Enc (q : C22ProjectiveRoot) (x : ℂ) (s : Series) : Prop :=
  ∃ a : CoeffRow, priceAt q 1 a = x ∧ ∀ n, n ≤ 6 → jet a n = s.coeff n

variable {q : C22ProjectiveRoot} {x y : ℂ} {s t : Series}

theorem Enc.annul (e : Enc q x s) (hx : x = 0) {n : ℕ} (hn : n ≤ 6) :
    s.coeff n = 0 := by
  obtain ⟨a,ha,hj⟩ := e
  rw [← hj _ hn]
  exact jet_annul (ha.trans hx) (by omega)

theorem Enc.int (q : C22ProjectiveRoot) (u : ℤ) : Enc q u u := by
  refine ⟨multiple u (spot 0),?_,?_⟩
  · rw [price_multiple,priceAt,pair_spot,mul_zero,capWave_zero,mul_one]
  intro n _
  rw [jet_scale,jet_spot,← map_intCast (Polynomial.C : F →+* Series) u,
    Polynomial.coeff_C]
  cases n with
  | zero => simp
  | succ n => simp

theorem Enc.one (q : C22ProjectiveRoot) : Enc q 1 1 := by
  simpa using Enc.int q 1

theorem Enc.zero (q : C22ProjectiveRoot) : Enc q 0 0 := by
  simpa using Enc.int q 0

theorem Enc.add (hx : Enc q x s) (hy : Enc q y t) : Enc q (x+y) (s+t) := by
  obtain ⟨a,ha,hj⟩ := hx
  obtain ⟨b,hb,hk⟩ := hy
  refine ⟨a+b,by rw [map_add,ha,hb],?_⟩
  intro n hn
  rw [jet_add,hj _ hn,hk _ hn,Polynomial.coeff_add]

theorem Enc.mul (hx : Enc q x s) (hy : Enc q y t) : Enc q (x*y) (s*t) := by
  obtain ⟨a,ha,hj⟩ := hx
  obtain ⟨b,hb,hk⟩ := hy
  refine ⟨conv a b,by rw [price_conv,ha,hb],?_⟩
  intro n hn
  rw [jet_prod a b (by omega : n ≤ 10),Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [hj i (by omega),hk (n-i) (by omega)]

theorem Enc.sum {I : Type} (U : Finset I) (f : I → ℂ) (g : I → Series)
    (h : ∀ i ∈ U, Enc q (f i) (g i)) : Enc q (∑ i ∈ U, f i) (∑ i ∈ U, g i) := by
  classical
  induction U using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Enc.zero q
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Enc.prod {I : Type} (U : Finset I) (f : I → ℂ) (g : I → Series)
    (h : ∀ i ∈ U, Enc q (f i) (g i)) : Enc q (∏ i ∈ U, f i) (∏ i ∈ U, g i) := by
  classical
  induction U using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty]; exact Enc.one q
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Enc.det {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} {N : Matrix I I Series} (h : ∀ i j, Enc q (M i j) (N i j)) :
    Enc q M.det N.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply Enc.sum
  intro σ _
  refine (Enc.int q (Equiv.Perm.sign σ : ℤ)).mul ?_
  exact Enc.prod _ _ _ fun i _ => h (σ i) i

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
