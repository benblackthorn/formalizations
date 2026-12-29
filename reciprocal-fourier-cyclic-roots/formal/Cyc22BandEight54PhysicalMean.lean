module

public import Cyc22BandEight54Transfer

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

private theorem listing {n : ℕ} {T : Finset K} (h : T.card = n) :
    ∃ f : Fin n → K, Function.Injective f ∧ Finset.univ.image f = T := by
  let E := (Finset.equivFinOfCardEq h).symm
  refine ⟨fun i => (E i).val,fun _ _ e => E.injective (Subtype.ext e),?_⟩
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (E i).property
  · intro hy
    obtain ⟨i,hi⟩ := E.surjective ⟨y,hy⟩
    exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

private theorem original (S : Finset K) : mount 0 1 S = S := by
  ext y
  simp only [mount_mem _ _ one_ne_zero,sub_zero,div_one]

variable {U V : Shore} {a : Fin 2}

theorem Shape.means (sh : Shape U V a) (fit : Fits (U,V)) (q : C22ProjectiveRoot)
    (pos : (U,V) ∈ positiveSites q 8 8) :
    (∑ y ∈ keys V 0,y) = ∑ y ∈ keys V 1,y := by
  obtain ⟨X,hx,mx⟩ := listing sh.x
  obtain ⟨Y,hy,my⟩ := listing sh.y
  obtain ⟨p,_,mp⟩ := listing sh.p
  obtain ⟨n,_,mn⟩ := listing sh.n
  let x : Fin 8 → K := fun i => Fin.addCases (m := 5) (n := 3) X Y i
  let t : Fin 8 → K := fun i => Fin.addCases (m := 4) (n := 4) p n i
  have first : firstFive x = X := by
    funext i
    simp only [firstFive,x,Fin.addCases_left]
  have last : lastThree x = Y := by
    funext i
    simp only [lastThree,x,Fin.addCases_right]
  have ev : evenSet t = keys V 0 := by
    simpa only [evenSet,t,Fin.addCases_left] using mp
  have od : oddSet t = keys V 1 := by
    simpa only [oddSet,t,Fin.addCases_right] using mn
  have zero := (sh.transfer fit q (fun i => (x i).val) (fun j => (t j).val)
    0 1 0 1
    (by simp only [ZMod.natCast_zmod_val,first,original,mx])
    (by simp only [ZMod.natCast_zmod_val,last,original,my])
    (by simp only [ZMod.natCast_zmod_val,ev,original])
    (by simp only [ZMod.natCast_zmod_val,od,original])).mp pos
  have e := mean_necessary (wave_primitive q one_ne_zero one_ne_zero) x t
    (by rw [first]; exact hx) (by rw [last]; exact hy)
    (by rw [ev,sh.p]) (by rw [od,sh.n]) zero
  rw [ev,od] at e
  exact e

/-- Equality would violate the room inequality at majority five,
even before the additional positive-rank estimates are used. -/
theorem Shape.different (sh : Shape U V a) (fit : Fits (U,V))
    (hv : V.card = 8) (five : majority U = 5) :
    keys V 0 ≠ keys V 1 := by
  intro e
  have v := (ConstantRows.oriented_sizes V 0).2.2
  rw [show opp (0 : Fin 2) = 1 by decide,e,Finset.inter_self,sh.n] at v
  have up : majority U + doubles V ≤ V.card := fit.1
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
