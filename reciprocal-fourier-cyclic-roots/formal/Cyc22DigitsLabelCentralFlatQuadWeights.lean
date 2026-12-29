module

public import Cyc22DigitsLabelCentralFlatQuadPartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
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

/-- Forward card contribution with a conditional reverse term. -/
abbrev cardPrice (f : Tariff) (i : Fin 4) (k : Fin (nCard i)) :=
  f (directed i k) + if (reversed i k).2 ≠ 1 then f (reversed i k) else 0

/-- Sum of card contributions for the entire representative deck. -/
abbrev deckPrice (f : Tariff) (i : Fin 4) :=
  ∑ k : Fin (nCard i), cardPrice f i k

theorem read_price (q : C22ProjectiveRoot) (f : Tariff) (i : Fin 4)
    (p : Form i) (hp : p ∈ forms i) : pay q f (stamp i p) = cardPrice f i p.1 := by
  obtain ⟨k,⟨r,a⟩,b,c,h,d⟩ := p
  have ha : a ∈ slopes (shapeIndex i) := form_mem.mp hp
  obtain ⟨_,hg,hf,_⟩ := card_paid q b c h d r (slope_unit ha) i k
  change pay q f (impression b c h d r a i k) = cardPrice f i k
  rw [pay,hg,hf]

theorem cut_count (i : Fin 4) :
    (cuts i ×ˢ (Finset.univ : Finset Facing)).card = 11*slopeCount (shapeIndex i)*88 := by
  have hb : (Finset.univ : Finset Facing).card = 88 := by
    rw [Finset.card_univ]
    unfold Facing ColumnCode
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,ZMod.card]
    decide
  rw [Finset.card_product,hb,cuts,Finset.card_product,Finset.card_univ,ZMod.card,count_slopes]

theorem print_price (q : C22ProjectiveRoot) (f : Tariff) (i : Fin 4) :
    (∑ p ∈ prints i, pay q f p) =
      ((11*slopeCount (shapeIndex i)*88 : ℕ) : ℤ) * deckPrice f i := by
  rw [prints,Finset.sum_image (stamp_inj i),Finset.sum_congr rfl (read_price q f i),
    forms,Finset.sum_product]
  simp only [Finset.sum_const,nsmul_eq_mul,cut_count,deckPrice,Finset.mul_sum]

theorem price_closed (q : C22ProjectiveRoot) (f : Tariff) (z : ℤ) :
    (∑ p ∈ sectorMasks q 5, taggedPrice q f z p) =
      ∑ i : Fin 4, ((11*slopeCount (shapeIndex i)*88 : ℕ) : ℤ) * deckPrice f i := by
  rw [weight_reduction,certified_eq,Finset.sum_biUnion prints_apart]
  exact Finset.sum_congr rfl fun i _ => print_price q f i

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
