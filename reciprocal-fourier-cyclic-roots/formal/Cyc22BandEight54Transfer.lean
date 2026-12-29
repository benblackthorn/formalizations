module

public import Cyc22BandEight54Physical
public import Cyc22BandEight54Mean
public import Cyc22BandEight54Cover
import Mathlib.Data.Fintype.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

private theorem aff_order {n : ℕ} {T : Finset K} (f : Fin n → K)
    (h : T.card = n) (z d : K) (e : mount z d (Finset.univ.image f) = T) :
    ∃ L : Fin n ≃ ↥T, ∀ i, (L i).val = z+d*f i := by
  unfold mount at e
  rw [Finset.image_image] at e
  have mem (i : Fin n) : z+d*f i ∈ T := by
    rw [← e]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let g (i : Fin n) : ↥T := ⟨z+d*f i,mem i⟩
  have sur : Function.Surjective g := by
    rintro ⟨y,ht⟩
    rw [← e] at ht
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
    exact ⟨i,Subtype.ext hi⟩
  have inj : Function.Injective g :=
    (Finite.injective_iff_surjective_of_equiv (f := g) (Finset.equivFinOfCardEq h).symm).mpr sur
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,fun _ => rfl⟩

private theorem layer_order {n m : ℕ} (U : Shore) (a : Fin 2)
    (x : Fin (n+m) → K) (z d : K)
    (p : (keys U a).card = n) (q : (keys U (opp a)).card = m)
    (hp : mount z d (Finset.univ.image (fun i : Fin n => x (i.castAdd m))) = keys U a)
    (hq : mount z d (Finset.univ.image (fun i : Fin m => x (Fin.natAdd n i))) =
      keys U (opp a)) :
    ∃ R : Fin (n+m) ≃ ↥U,
      (∀ i, parity (R i).val = if i.val < n then a else opp a) ∧
      (∀ i, keyResidue (R i).val = z+d*x i) := by
  obtain ⟨X,hX⟩ := aff_order _ p z d hp
  obtain ⟨Y,hY⟩ := aff_order _ q z d hq
  refine ⟨joined U a X Y,joined_tags U a X Y,?_⟩
  intro i
  refine Fin.addCases (m := n) (n := m) (fun k => ?_) (fun k => ?_) i
  · rw [joined_left,onLayer_residue,hX]
  · rw [joined_right,onLayer_residue,hY]

variable {U V : Shore} {a : Fin 2}

/-- Read back the **physical** minor at q. Exponents need not start
in their least-residue range. The condition is on each image separately,
not the erased union of either shore. -/
theorem Shape.transfer (sh : Shape U V a) (fit : Fits (U,V))
    (q : C22ProjectiveRoot) (A B : Fin 8 → ℕ) (z d c e : K)
    (hx : mount z d (Finset.univ.image (firstFive (fun i => (A i : K)))) = keys U a)
    (hy : mount z d (Finset.univ.image (lastThree (fun i => (A i : K)))) = keys U (opp a))
    (hp : mount c e (evenSet (fun j => (B j : K))) = keys V 0)
    (hn : mount c e (oddSet (fun j => (B j : K))) = keys V 1) :
    (U,V) ∈ positiveSites q 8 8 ↔ (bank (wave q d e) A B).det = 0 := by
  obtain ⟨R,rt,rx⟩ :=
    layer_order (n := 5) (m := 3) U a (fun i => (A i : K)) z d sh.x sh.y hx hy
  have v : opp (0 : Fin 2) = 1 := by decide
  have n : (keys V (opp 0)).card = 4 := by rw [v,sh.n]
  obtain ⟨C,ct,cx⟩ :=
    layer_order (n := 4) (m := 4) V 0 (fun j => (B j : K)) c e sh.p n hp
      (by rw [v]; exact hn)
  rw [v] at ct
  have hu : U.card = 8 := by simpa using (Fintype.card_congr R).symm
  have hv : V.card = 8 := by simpa using (Fintype.card_congr C).symm
  rw [FullSigned.det_iff_rank_lt,← ordered_rank q a R C A B z d c e rt ct rx cx]
  constructor
  · intro pos
    unfold positiveSites at pos
    obtain ⟨_,_,h⟩ := Finset.mem_filter.mp pos
    rw [loss_sites] at h
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at h
    omega
  · intro drop
    unfold positiveSites
    refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,fit,?_⟩
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
