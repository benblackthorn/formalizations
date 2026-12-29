module

public import Cyc22IntegralScale

/-! Exact missing residues after scaling the physical column, with no parity assignment. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

/-- Description of the two missing sites as unit displacements from a center. -/
@[expose] def Holes (W : Shore) (z : F) : Prop :=
  ∀ x : F, x ∉ occupied W ↔ x = z + 1 ∨ x = z - 1

theorem Holes.square {W : Shore} {z : F} (h : Holes W z) (x : F) :
    x ∉ occupied W ↔ (x - z) ^ 2 = 1 := by
  rw [h x]
  constructor
  · rintro (rfl | rfl) <;> ring
  · intro e
    have he : (x - (z + 1)) * (x - (z - 1)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem missing {W : Shore} (hc : (occupied W).card = 9) :
    ∃ x y : F, x ≠ y ∧ ∀ t, t ∉ occupied W ↔ t = x ∨ t = y := by
  let R := (occupied W)ᶜ
  have hr : R.card = 2 := by
    rw [show R = (occupied W)ᶜ from rfl, Finset.card_compl, ZMod.card, hc]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (R.erase x).card = 1 by
    rw [Finset.card_erase_of_mem hx, hr])
  have he : insert x ({y} : Keys) = R := by rw [← hy, Finset.insert_erase hx]
  have hne : x ≠ y := by
    intro e
    have hm : y ∈ R.erase x := by rw [hy, Finset.mem_singleton]
    exact (Finset.mem_erase.mp hm).1 e.symm
  refine ⟨x, y, hne, fun t => ?_⟩
  rw [← Finset.mem_compl]
  change t ∈ R ↔ _
  rw [← he, Finset.mem_insert, Finset.mem_singleton]

theorem scale_holes {W : Shore} (hc : (occupied W).card = 9) :
    ∃ (a : ZMod 5) (z : F), Holes (turn (a, 0) W) z := by
  obtain ⟨x, y, hne, h⟩ := missing hc
  obtain ⟨a, z, he⟩ := scale_pair hne
  have e (t : F) : t ∉ occupied (turn (a, 0) W) ↔
      t = slope a * x ∨ t = slope a * y := by
    have hf : t ∈ occupied (turn (a, 0) W) ↔ t / slope a ∈ occupied W := by
      rw [turn_occupied, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hx : slope a * u / slope a = u :=
          (div_eq_iff (slope_ne a)).mpr (mul_comm _ _)
        rw [hx]
        exact hu
      · intro ht
        refine ⟨_, ht, ?_⟩
        exact (mul_comm _ _).trans (div_mul_cancel₀ _ (slope_ne a))
    rw [not_congr hf, h, div_eq_iff (slope_ne a), div_eq_iff (slope_ne a),
      mul_comm x, mul_comm y]
  refine ⟨a, z, fun t => ?_⟩
  rw [e]
  rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
  · rw [hx, hy, or_comm]

theorem centered_holes (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ (a : ZMod 5) (z : F), Holes (turn (a, 0) p.2) z := by
  apply scale_holes
  rw [centered, Finset.mem_filter, mem_oneSites, mem_shape] at hp
  have hd := hp.1.2.2.2.2
  have hc := hp.1.1.2
  rw [doubles, ← occupied_card] at hd
  omega

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
