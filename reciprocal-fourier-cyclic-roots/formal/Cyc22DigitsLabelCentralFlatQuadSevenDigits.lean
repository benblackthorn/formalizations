module

public import Cyc22DigitsLabelCentralFlatQuadSevenEncoding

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

/-- Six relative jets, stored as ordinary finite polynomials. -/
@[expose] def packet (f : ℕ → F) : Series :=
  ∑ n ∈ Finset.range 7, Polynomial.monomial n (f n)

theorem packet_get (f : ℕ → F) {n : ℕ} (hn : n ≤ 6) :
    (packet f).coeff n = f n := by
  rw [packet,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem n
    (Finset.mem_range.mpr (by omega)),Polynomial.coeff_monomial_same]
  intro i _ h
  exact Polynomial.coeff_monomial_of_ne _ h.symm

/-- Unscaled positive-character exponential in the relative variable. -/
abbrev exponential (d : F) :=
  packet fun n => d^n / (n.factorial : F)

theorem Enc.wave (q : C22ProjectiveRoot) (d : F) :
    Enc q (capWave q d) (exponential d) := by
  refine ⟨spot d,?_,?_⟩
  · rw [priceAt,pair_spot,one_mul]
  intro n hn
  rw [jet_spot,exponential,packet_get _ hn]

theorem Enc.congr {q : C22ProjectiveRoot} {x : ℂ} {s t : Series}
    (h : Enc q x s) (he : ∀ n, n ≤ 6 → s.coeff n = t.coeff n) : Enc q x t := by
  obtain ⟨a,ha,hj⟩ := h
  exact ⟨a,ha,fun n hn => (hj n hn).trans (he n hn)⟩

/-- Wave matrix on ordered row residues and a quartet. -/
abbrev patch (q : C22ProjectiveRoot) (x y : Row F) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun i => waveRow q y (x i))

theorem patch_get (q : C22ProjectiveRoot) (x y : Row F) (i j : Fin 4) :
    patch q x y i j = capWave q (x i*y j) := rfl

theorem patch_blade (q : C22ProjectiveRoot) (y : Row F) (a b c d : F) :
    (patch q ![a,b,c,d] y).det =
      blade (waveRow q y a) (waveRow q y b) (waveRow q y c) (waveRow q y d) := by
  rw [blade_matrix]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem patch_back (q : C22ProjectiveRoot) (t : Row F) (a b c d : F) :
    (patch q ![a,b,c,d] (-t)).det =
      blade (backRow q t a) (backRow q t b) (backRow q t c) (backRow q t d) := by
  rw [patch_blade]
  have e (r : F) : waveRow q (-t) r = backRow q t r := by
    funext j
    simp only [waveRow,backRow,Pi.neg_apply,mul_neg,neg_mul]
  rw [e,e,e,e]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
