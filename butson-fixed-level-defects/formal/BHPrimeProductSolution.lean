module

public import BHPrimeProductStatement
import BHPrimeProductCount
import BHT11ShiftTowerRank
import BHT11ShiftTowerBare
import BHT11ShiftSectorSum
import BHBalancedTurn
import BHT11ShiftPair
import BHT11ShiftGram

public section

namespace Butson.PrimeProduct
open BHT11Amplify PrimeClock ShiftChart
open BHP3Rect.Numbered (rows)

section
variable {p : ℕ} [Fact p.Prime] {ζ : ℂ}

private abbrev swap (p : ℕ) := Equiv.prodComm (ZMod p) (ZMod p)

private theorem base_eq (π : ZMod p → Equiv.Perm (ZMod p)) :
    base ζ π = BHP12Block.turn (swap p) (Equiv.refl _) (seed ζ π (fun _ _ => 0)) := by
  apply Matrix.ext
  intro i j
  change ζ ^ (i.1 * j.1 + i.2 * π i.1 j.2).val =
    ζ ^ (j.1 * i.1 + π i.1 j.2 * i.2 + 0).val
  rw [add_zero, mul_comm j.1, mul_comm (π i.1 j.2)]

private theorem product_eq (π : ZMod p → Equiv.Perm (ZMod p)) (r : ℕ) :
    product ζ π r = BHP12Block.turn (Equiv.prodCongr (swap p) (Equiv.refl _))
      (Equiv.refl _) (paired (r := r) (p := p) (seed ζ π (fun _ _ => 0)) ζ) := by
  apply Matrix.ext
  intro i j
  change base ζ π i.1 j.1 * (∏ k : Fin r, ζ ^ (i.2 k * j.2 k).val) =
    seed ζ π (fun _ _ => 0) (swap p j.1) i.1 * (∏ k : Fin r, ζ ^ (j.2 k * i.2 k).val)
  rw [base_eq]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => by rw [mul_comm])

variable {K : Type} [Field K]

private theorem base_total (hz : IsPrimitiveRoot ζ p) (π : ZMod p → Equiv.Perm (ZMod p))
    (σ : K →+* ℂ) :
    full σ (base ζ π) = Module.finrank K (rows σ (seed ζ π (fun _ _ => 0))) :=
  turned_full σ (balanced hz π (fun _ _ => 0)) (swap p) (base_eq π) (0,0) rfl

private theorem product_total (hz : IsPrimitiveRoot ζ p) (π : ZMod p → Equiv.Perm (ZMod p))
    (r : ℕ) (σ : K →+* ℂ) :
    full σ (product ζ π r) =
      Module.finrank K (rows σ (paired (r := r) (p := p) (seed ζ π (fun _ _ => 0)) ζ)) :=
  turned_full σ (paired_balanced hz (balanced hz π (fun _ _ => 0)) r)
    (Equiv.prodCongr (swap p) (Equiv.refl _)) (product_eq π r) ((0,0),fun _ => 0) rfl

private theorem count (hz : IsPrimitiveRoot ζ p) (π : ZMod p → Equiv.Perm (ZMod p))
    (U : Set (ZMod p)ˣ) (hU : 1 ∈ U) (r : ℕ) :
    let m := fun t => ∑ h : ZMod p, Module.finrank ℂ (sector ζ π (fun _ _ => 0) U h t)
    FifthCount.total r m + p * (p - 1) * (p^r)^2 =
      m 0 * (p^r)^2 + p * (p - 1) * p^r := by
  intro m
  apply FifthCount.prime_total
  intro t ht
  have e := sector_sum hz π (fun _ _ => 0) U hU t
  rw [ite_eq_right ht] at e
  exact e

end

/-- The same frequency count applies to one twist and the joint family. -/
theorem exact_product :
    ∀ (p : ℕ) [Fact p.Prime] (ζ : ℂ), IsPrimitiveRoot ζ p →
    ∀ (π : ZMod p → Equiv.Perm (ZMod p)) (r : ℕ),
      let M := p ^ r
      let w := p * (p - 1)
      full Complex.ofRealHom (Butson.PrimeProduct.product ζ π r) + w * M^2 =
        full Complex.ofRealHom (Butson.PrimeProduct.base ζ π) * M^2 + w * M ∧
      full (Rat.castHom ℂ) (Butson.PrimeProduct.product ζ π r) + w * M^2 =
        full (Rat.castHom ℂ) (Butson.PrimeProduct.base ζ π) * M^2 + w * M := by
  intro q _ ξ hz π r M w
  rw [product_total hz, base_total hz, product_total hz, base_total hz,
    Tower.real_total hz, Tower.rational_total hz,
    ← Tower.real_seed hz, ← Tower.rational_seed hz]
  exact ⟨count hz π {1} (Set.mem_singleton _) r, count hz π Set.univ (Set.mem_univ _) r⟩

/-- A genuine Fourier factor applied to the binary identity profile. -/
theorem binary_product :
    full Complex.ofRealHom (product (-1) (fun _ => Equiv.refl (ZMod 2)) 1) + 8 =
      full Complex.ofRealHom (base (-1) (fun _ => Equiv.refl (ZMod 2))) * 4 + 4 ∧
    full (Rat.castHom ℂ) (product (-1) (fun _ => Equiv.refl (ZMod 2)) 1) + 8 =
      full (Rat.castHom ℂ) (base (-1) (fun _ => Equiv.refl (ZMod 2))) * 4 + 4 :=
  exact_product 2 (-1) (IsPrimitiveRoot.neg_one 0 (by decide)) (fun _ => Equiv.refl _) 1

end Butson.PrimeProduct
