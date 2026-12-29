module

public import Cyc22PaleyBandSevenParityWave
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

/-- Ordered panel of four pairwise distinct field residues. -/
structure Panel where
  /-- Initial site of the ordered four-point panel. -/
  a : F
  /-- Second site of the ordered four-point panel. -/
  b : F
  /-- Third site of the ordered four-point panel. -/
  c : F
  /-- Final site of the ordered four-point panel. -/
  d : F
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

/-- Unordered residue set of the four panel entries. -/
@[expose] def Panel.points (p : Panel) : Keys := {p.a,p.b,p.c,p.d}

theorem Panel.card (p : Panel) : p.points.card = 4 :=
  Finset.card_eq_four.mpr ⟨_,_,_,_,p.ab,p.ac,p.ad,p.bc,p.bd,p.cd,rfl⟩

theorem panel_of_card {S : Keys} (hs : S.card = 4) :
    ∃ p : Panel, S = p.points := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆,hs'⟩ := Finset.card_eq_four.mp hs
  exact ⟨⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆⟩,hs'⟩

theorem Panel.mem (p : Panel) (x : F) :
    x ∈ p.points ↔ x = p.a ∨ x = p.b ∨ x = p.c ∨ x = p.d := by
  simp only [Panel.points,Finset.mem_insert,Finset.mem_singleton]

theorem affine_inj {a : F} (ha : a ≠ 0) (b : F) :
    Function.Injective (fun x : F => b + a*x) :=
  fun _ _ h => mul_left_cancel₀ ha (add_left_cancel h)

/-- A permutation of a four-set induced by an affine map with a fixed
point has very small multiplier order. The fixed point need not belong
to the four-set. -/
theorem small_order {S : Keys} (hs : S.card = 4) {a b c : F}
    (ha : a ≠ 0) (hc : b + a*c = c) (h : ∀ x ∈ S, b + a*x ∈ S) :
    a^3 = 1 ∨ a^4 = 1 := by
  let P := S.erase c
  let f := fun x : F => b + a*x
  have hi : Function.Injective f := affine_inj ha b
  have him : P.image f = P := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective P hi).ge
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨fun h' => hne (hi (h'.trans hc.symm)),h x hx'⟩
  have hp : (∏ x ∈ P, (x-c)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun _ hx => sub_ne_zero.mpr (Finset.mem_erase.mp hx).1)
  have hg : a^P.card = 1 := by
    apply mul_right_cancel₀ hp
    rw [one_mul,← Finset.prod_const,← Finset.prod_mul_distrib]
    calc
      _ = ∏ x ∈ P, (f x - c) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        change a * (x-c) = b+a*x-c
        calc
          _ = b+a*x-(b+a*c) := by ring
          _ = _ := by rw [hc]
      _ = ∏ x ∈ P.image f, (x-c) := by rw [Finset.prod_image hi.injOn]
      _ = _ := by rw [him]
  by_cases hz : c ∈ S
  · left
    simpa only [P,Finset.card_erase_of_mem hz,hs] using hg
  · right
    simpa only [P,Finset.erase_eq_of_notMem hz,hs] using hg

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
