module

public import Cyc22BandSevenMajorityFiveColumns
public import Cyc22BandEight64NoHoleRowMount
public import Cyc22TwelvePairIndex

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount shortPair)

/-- The left and right images label two *different* physical layers.
Surjectivity and the cardinality of the original shore force a bijection. -/
theorem realized_order (U : Shore) (α : Fin 2) (z u : K) {n m : ℕ}
    (W : Fin (n+m) → ℕ) (hc : U.card = n+m)
    (hl : keys U α = mount z u (Finset.univ.image
      (fun i : Fin n => (W (i.castAdd m) : K))))
    (hr : keys U (opp α) = mount z u (Finset.univ.image
      (fun i : Fin m => (W (Fin.natAdd n i) : K)))) :
    ∃ f : Fin (n+m) ≃ ↥U, ∀ i,
      parity (f i).val = (if i.val < n then α else opp α) ∧
      AdjFold.Twelve.residue (f i).val = z+u*(W i : K) := by
  let tag (i : Fin (n+m)) := if i.val < n then α else opp α
  let x (i : Fin (n+m)) := z+u*(W i : K)
  have mem (i : Fin (n+m)) : x i ∈ keys U (tag i) := by
    refine Fin.addCases (m := n) (n := m) (fun j => ?_) (fun j => ?_) i
    · unfold tag
      rw [ite_eq_left (show (j.castAdd m).val < n from j.isLt),hl]
      exact Finset.mem_image.mpr
        ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
    · have hj : ¬ (Fin.natAdd n j).val < n := Nat.not_lt.mpr (Nat.le_add_right _ _)
      unfold tag
      rw [ite_eq_right hj,hr]
      exact Finset.mem_image.mpr
        ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
  let g (i : Fin (n+m)) : ↥U := ⟨site (tag i) (x i),mem_keys.mp (mem i)⟩
  have sur : Function.Surjective g := by
    intro j
    have hj := key_read j
    have back := site_of_coord j.val
    rcases fork (parity j.val) α with h | h
    · rw [h,hl] at hj
      rw [h] at back
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      refine ⟨i.castAdd m,Subtype.ext ?_⟩
      change site (tag (i.castAdd m)) (x (i.castAdd m)) = j.val
      unfold tag
      rw [ite_eq_left (show (i.castAdd m).val < n from i.isLt),
        show x (i.castAdd m) = AdjFold.Twelve.residue j.val from eq,back]
    · rw [h,hr] at hj
      rw [h] at back
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      refine ⟨Fin.natAdd n i,Subtype.ext ?_⟩
      change site (tag (Fin.natAdd n i)) (x (Fin.natAdd n i)) = j.val
      have hi : ¬ (Fin.natAdd n i).val < n := Nat.not_lt.mpr (Nat.le_add_right _ _)
      unfold tag
      rw [ite_eq_right hi,show x (Fin.natAdd n i) = AdjFold.Twelve.residue j.val from eq,back]
  have bij := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨sur,by simp [hc]⟩
  exact ⟨Equiv.ofBijective g bij,fun i => ⟨parity_site _ _,residue_site _ _⟩⟩

theorem dyad_mounted (r : Fin 462) (z u : K) :
    mount z u (Finset.univ.image
      (fun i : Fin 2 => (rowExponents r (Fin.natAdd 5 i) : K))) = shortPair z u := by
  have two : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  rw [two,Finset.image_insert,Finset.image_singleton,mount,
    Finset.image_insert,Finset.image_singleton]
  change ({z+u*(rowExponents r 5 : K),z+u*(rowExponents r 6 : K)} : Finset K) = _
  rw [(dyad_read r).1,(dyad_read r).2,mul_one,mul_neg,mul_one,← sub_eq_add_neg,shortPair]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
