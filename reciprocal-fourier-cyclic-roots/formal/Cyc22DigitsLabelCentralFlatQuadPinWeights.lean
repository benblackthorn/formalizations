module

public import Cyc22DigitsLabelCentralFlatQuadCarrier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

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

/-- Sum of the forward bin and the omitted-site bin contributions. -/
abbrev fusePrice (f : Tariff) (i : Fin 4) (j : Fin (nCard i)) :=
  f (directed i j) + f (holeBin i j)

/-- Sum of paired-word prices over the cards of a representative. -/
abbrev pairedPrice (f : Tariff) (i : Fin 4) := ∑ j : Fin (nCard i), fusePrice f i j

theorem reseal_price (q : C22ProjectiveRoot) (f : Tariff) (i : Fin 4)
    (p : PinForm i) (hp : p ∈ pinForms i) : pinPay q f (sealD i p) = fusePrice f i p.1 := by
  obtain ⟨j,⟨r,a⟩,b,c,h,k⟩ := p
  have ha : a ∈ slopes (shapeIndex i) := (pinForm_mem.mp hp).1
  have hn : h ≠ k := (pinForm_mem.mp hp).2
  obtain ⟨_,_,hg,hf,_⟩ := pin_pair q b c hn r (slope_unit ha) i j
  change pinPay q f (Dgrid b c h k r a i j) = fusePrice f i j
  rw [pinPay,hg,hf]

theorem pin_cut_count (i : Fin 4) :
    (cuts i ×ˢ pinFace).card = 11*slopeCount (shapeIndex i)*440 := by
  have hb : pinFace.card = 440 := by
    rw [pinFace,Finset.card_product,Finset.card_univ,pin_size]; decide
  rw [Finset.card_product,hb,cuts,Finset.card_product,Finset.card_univ,ZMod.card,count_slopes]

theorem pin_print_price (q : C22ProjectiveRoot) (f : Tariff) (i : Fin 4) :
    (∑ p ∈ pinPrints i, pinPay q f p) =
      ((11*slopeCount (shapeIndex i)*440 : ℕ) : ℤ) * pairedPrice f i := by
  rw [pinPrints,Finset.sum_image (sealD_inj i),Finset.sum_congr rfl (reseal_price q f i),
    pinForms,Finset.sum_product]
  simp only [Finset.sum_const,nsmul_eq_mul,pin_cut_count,pairedPrice,Finset.mul_sum]

theorem punctured_price (q : C22ProjectiveRoot) (f : Tariff) (z : ℤ) :
    (∑ p ∈ punctured, taggedPrice q f z p) =
      ∑ i : Fin 4, ((11*slopeCount (shapeIndex i)*440 : ℕ) : ℤ) * pairedPrice f i := by
  rw [pin_price,carriersD_eq,Finset.sum_biUnion pinPrints_apart]
  exact Finset.sum_congr rfl fun i _ => pin_print_price q f i

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
