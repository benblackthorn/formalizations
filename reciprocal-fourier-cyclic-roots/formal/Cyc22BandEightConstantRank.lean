module

public import Cyc22BandEightConstantSigned
public import Cyc22SquareKeys
public import Cyc22TwelveRank
public import Cyc22SquareNullity

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
local notation "keyResidue" => AdjFold.Twelve.residue
namespace ConstantFourier
attribute [local irreducible] ConstantMasks.original ConstantRows.rows

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (sign phase opp opp_ne site parity residue parity_site residue_site site_of_coord
 positive_entry_drop)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (fork)

theorem layer {U : Shore} {e : Fin 2} {f : K → ℂ}
    (hf : ∀ x : K, x ∉ keys U e → f x = 0) :
    (∑ i : ↥U, if parity i.val = e then f (keyResidue i.val) else 0) =
      ∑ x : K, f x := by
  calc
    _ = ∑ i : ↥U, ∑ x : K, if site e x = i.val then f x else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases h : parity i.val = e
      · have eq (x : K) : site e x = i.val ↔ x = keyResidue i.val := by
          constructor
          · intro hx
            rw [← hx,residue_site]
          · rintro rfl
            rw [← h,site_of_coord]
        simp [eq,h]
      · have ne (x : K) : site e x ≠ i.val := by
          intro hx
          apply h
          rw [← hx,parity_site]
        simp [ne,h]
    _ = ∑ x : K, f x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases h : x ∈ keys U e
      · have hu : site e x ∈ U := mem_keys.mp h
        let j : ↥U := ⟨site e x,hu⟩
        have eq (i : ↥U) : site e x = i.val ↔ j = i :=
          ⟨fun a => Subtype.ext a,fun a => congrArg Subtype.val a⟩
        simp [eq]
      · simp [hf x h]

/-- Function on sites choosing a residue signal according to parity. -/
@[expose] def pick (α : Fin 2) (R S : K → ℂ) (i : Fin 22) : ℂ :=
  if parity i = α then R (keyResidue i) else S (keyResidue i)

theorem gather {U : Shore} {α : Fin 2} {R S : K → ℂ}
    (hr : ∀ x : K, x ∉ keys U α → R x = 0)
    (hs : ∀ x : K, x ∉ keys U (opp α) → S x = 0) (F : Fin 2 → K → ℂ) :
    (∑ i : ↥U, pick α R S i.val * F (parity i.val) (keyResidue i.val)) =
      (∑ x : K, R x * F α x) + ∑ x : K, S x * F (opp α) x := by
  have r (x : K) (h : x ∉ keys U α) : R x * F α x = 0 := by rw [hr x h,zero_mul]
  have s (x : K) (h : x ∉ keys U (opp α)) : S x * F (opp α) x = 0 := by
    rw [hs x h,zero_mul]
  rw [← layer (f := fun x => R x * F α x) r,
    ← layer (f := fun x => S x * F (opp α) x) s,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases fork (parity i.val) α with h | h <;>
    simp [pick,h,opp_ne α,Ne.symm (opp_ne α)]

theorem rank_loss (q : C22ProjectiveRoot) {U V : Shore}
    (p : (U,V) ∈ ConstantMasks.original) :
    (c22OrderedFourierMinor q U V).rank < U.card ∧ 0 < loss q (sites (U,V)) := by
  obtain ⟨α,β,a,b,o,s,R,S,_,hp,_,_,_,_,hr,hs,hn,hw⟩ := original_wave q p
  have hd : (c22OrderedFourierMinor q U V).rank < U.card := by
    apply (positive_entry_drop q U V).mpr
    refine ⟨fun i => pick α R S i.val,?_,?_⟩
    · have ha : a ∈ keys U (opp α) := by rw [hp]; simp
      have hu : site (opp α) a ∈ U := mem_keys.mp ha
      refine ⟨⟨_,hu⟩,?_⟩
      change pick α R S (site (opp α) a) ≠ 0
      rw [pick,parity_site,residue_site,ite_eq_right (opp_ne α)]
      exact hn
    · intro j
      let F : Fin 2 → K → ℂ := fun e x => sign e (parity j.val) * phase q (x * keyResidue j.val)
      change (∑ i : ↥U, pick α R S i.val * F (parity i.val) (keyResidue i.val)) = 0
      rw [gather hr hs F]
      exact hw j
  refine ⟨hd,?_⟩
  rw [loss_sites]
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
  omega

end ConstantFourier
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
