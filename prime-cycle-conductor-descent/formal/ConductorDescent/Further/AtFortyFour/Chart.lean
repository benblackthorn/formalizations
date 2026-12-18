module

public import ConductorDescent.Further.AtFortyFour.Masks.Signs
public import ConductorDescent.Further.AtFortyFour.Masks.Residues
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Affine coordinates on an abelian group of order forty-four

Only differences of time indices matter. We keep the map on
displacements separate to allow translations of the time origin.
-/

public section

namespace ConductorDescent.FortyFour

/-- A site consists of a fibre index and its position modulo eleven. -/
abbrev Site := I × J

/-- Coordinates on the time group with a freely chosen origin and a separate map for lags. -/
structure Chart (k : Bool) (G : Type*) [Group G] where
  /-- Send a fibre and position to the corresponding time site. -/
  point : Site ≃ G
  /-- Send a coordinate displacement to the group element acting by right translation. -/
  lag : Site ≃ G
  move : ∀ c d i j, point (c,i) * lag (d,j) = point (plus k c d, i+j)

private def pair (i : I) : ZMod 2 × ZMod 2 := (i.val, ↑(i.val/2))

private theorem four {H : Type*} [Group H] (h : Nat.card H = 4) :
    ∃ k : Bool, ∃ f : I ≃ H, ∀ c d, f (plus k c d) = f c * f d := by
  by_cases hc : IsCyclic H
  · let e : Multiplicative (ZMod 4) ≃* H := mulEquivOfCyclicCardEq (by
      rw [h]
      exact (Nat.card_congr Multiplicative.ofAdd.symm).trans (Nat.card_zmod 4))
    let g : I ≃ ZMod 4 := Equiv.refl _
    refine ⟨true, g.trans (Multiplicative.ofAdd.trans e.toEquiv), fun c d => ?_⟩
    exact e.map_mul (Multiplicative.ofAdd (g c)) (Multiplicative.ofAdd (g d))
  have : IsKleinFour H := ⟨h, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two h).mp hc⟩
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv
    (G₁ := Multiplicative (ZMod 2 × ZMod 2)) (G₂ := H)
  have onto : Function.Bijective pair := by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide +kernel
  let g := Equiv.ofBijective pair onto
  refine ⟨false, g.trans (Multiplicative.ofAdd.trans e.toEquiv), fun c d => ?_⟩
  have prop : ∀ i j, pair (plus false i j) = pair i + pair j := by decide +kernel
  change e (Multiplicative.ofAdd (pair (plus false c d))) = _
  rw [prop]
  exact e.map_mul (Multiplicative.ofAdd (pair c)) (Multiplicative.ofAdd (pair d))

variable {G : Type*} [CommGroup G] {k : Bool}

theorem coordinates [Finite G] (size : Nat.card G = 44) :
    ∃ k, Nonempty (Chart k G) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨P, hp⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 2)
    (by rw [size]; decide)
  obtain ⟨Q, hq⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 11 (n := 1)
    (by rw [size]; decide)
  rw [pow_one] at hq
  obtain ⟨k, f, add⟩ := four hp
  let g : Multiplicative J ≃* Q := mulEquivOfPrimeCardEq (by
    exact (Nat.card_congr Multiplicative.ofAdd.symm).trans (Nat.card_zmod 11)) hq
  have h := Subgroup.isComplement'_of_coprime (H := P) (K := Q)
    (by rw [hp, hq, size]; rfl) (by rw [hp, hq]; decide)
  let join : P × Q ≃ G := Equiv.ofBijective (fun z => z.1.val * z.2.val) h
  let point := (f.prodCongr (Multiplicative.ofAdd.trans g.toEquiv)).trans join
  refine ⟨k, ⟨⟨point, point, ?_⟩⟩⟩
  intro c d i j
  have gadd : g (Multiplicative.ofAdd (i+j)) =
      g (Multiplicative.ofAdd i) * g (Multiplicative.ofAdd j) := g.map_mul _ _
  change ((f c : G) * (g (Multiplicative.ofAdd i) : G)) *
    ((f d : G) * (g (Multiplicative.ofAdd j) : G)) =
    (f (plus k c d) : G) * (g (Multiplicative.ofAdd (i+j)) : G)
  rw [add, gadd, Subgroup.coe_mul, Subgroup.coe_mul, mul_mul_mul_comm]

end ConductorDescent.FortyFour
