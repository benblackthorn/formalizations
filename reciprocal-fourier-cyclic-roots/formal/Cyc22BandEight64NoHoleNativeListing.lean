module

public import Cyc22BandEightConstantRowsShore
public import Mathlib.Logic.Equiv.Fin.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (fork)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

theorem cast_site_residue (j : Fin 22) :
    (residue j : K) = AdjFold.Twelve.residue j := by
  revert j
  decide +kernel

/-- One physical site per key in the specified layer, not one per
distinct residue in the union of the layers. -/
def onLayer (U : Shore) (a : Fin 2) (x : ↥(keys U a)) : ↥U :=
  ⟨site a x.val, mem_keys.mp x.property⟩

theorem onLayer_parity (U : Shore) (a : Fin 2) (x : ↥(keys U a)) :
    parity (onLayer U a x).val = a := by
  change parity (site a x.val) = a
  rw [parity_site]

theorem onLayer_residue (U : Shore) (a : Fin 2) (x : ↥(keys U a)) :
    AdjFold.Twelve.residue (onLayer U a x).val = x.val := by
  rw [← cast_site_residue]
  change residue (site a x.val) = x.val
  rw [cast_site_residue, residue_site]

private theorem onLayer_injective (U : Shore) (a : Fin 2) :
    Function.Injective (onLayer U a) := by
  intro x y h
  apply Subtype.ext
  simpa only [onLayer_residue] using congrArg (fun t : ↥U => AdjFold.Twelve.residue t.val) h

private theorem onLayer_separate (U : Shore) (a : Fin 2)
    (x : ↥(keys U a)) (y : ↥(keys U (opp a))) :
    onLayer U a x ≠ onLayer U (opp a) y := by
  intro h
  apply opp_ne a
  simpa only [onLayer_parity] using congrArg (fun t : ↥U => parity t.val) h.symm

/-- Join the two actual subtype orders. The CRT inverse at the chosen
parity recovers the label even when its other-parity copy is present. -/
def joined (U : Shore) (a : Fin 2) {n m : ℕ}
    (X : Fin n ≃ ↥(keys U a)) (Y : Fin m ≃ ↥(keys U (opp a))) :
    Fin (n+m) ≃ ↥U := by
  let f : ↥(keys U a) ⊕ ↥(keys U (opp a)) → ↥U :=
    Sum.elim (onLayer U a) (onLayer U (opp a))
  refine (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).symm.trans
    ((Equiv.sumCongr X Y).trans (Equiv.ofBijective f ⟨?_,?_⟩))
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (onLayer_injective U a h)
    · exact (onLayer_separate U a x y h).elim
    · exact (onLayer_separate U a y x h.symm).elim
    · exact congrArg Sum.inr (onLayer_injective U (opp a) h)
  · intro i
    have back : site (parity i.val) (AdjFold.Twelve.residue i.val) = i.val :=
      site_of_coord i.val
    have mem := key_read i
    rcases fork (parity i.val) a with he | he
    · rw [he] at back mem
      exact ⟨.inl ⟨AdjFold.Twelve.residue i.val,mem⟩,Subtype.ext back⟩
    · rw [he] at back mem
      exact ⟨.inr ⟨AdjFold.Twelve.residue i.val,mem⟩,Subtype.ext back⟩

theorem joined_left (U : Shore) (a : Fin 2) {n m : ℕ}
    (X : Fin n ≃ ↥(keys U a)) (Y : Fin m ≃ ↥(keys U (opp a))) (i : Fin n) :
    joined U a X Y (i.castAdd m) = onLayer U a (X i) := by
  unfold joined
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem joined_right (U : Shore) (a : Fin 2) {n m : ℕ}
    (X : Fin n ≃ ↥(keys U a)) (Y : Fin m ≃ ↥(keys U (opp a))) (i : Fin m) :
    joined U a X Y (Fin.natAdd n i) = onLayer U (opp a) (Y i) := by
  unfold joined
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem joined_tags (U : Shore) (a : Fin 2) {n m : ℕ}
    (X : Fin n ≃ ↥(keys U a)) (Y : Fin m ≃ ↥(keys U (opp a))) (i : Fin (n+m)) :
    parity (joined U a X Y i).val = if i.val < n then a else opp a := by
  refine Fin.addCases (m := n) (n := m) (fun j => ?_) (fun j => ?_) i
  · rw [joined_left, onLayer_parity, ite_eq_left]
    exact j.isLt
  · rw [joined_right, onLayer_parity, ite_eq_right]
    exact Nat.not_lt.mpr (Nat.le_add_right n j.val)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
