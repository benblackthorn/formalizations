module

public import Cyc22BandEight64NoHoleUnequalAffine
public import Cyc22BandEight64NoHoleInverseBlocks
import Mathlib.Data.Fintype.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Recover a permutation of the actual eight labels from equality
of the two block images. A residue shared across blocks is allowed. -/
private theorem tagged_permutation (m : ℕ) (x y : Fin 8 → K)
    (unique : ∀ i j : Fin 8, (i.val < m ↔ j.val < m) → x i = x j → i = j)
    (matchKey : ∀ i : Fin 8, ∃ j : Fin 8, (j.val < m ↔ i.val < m) ∧ y j = x i) :
    ∃ e : Equiv.Perm (Fin 8), ∀ i, ((e i).val < m ↔ i.val < m) ∧ y (e i) = x i := by
  let f (i : Fin 8) := Classical.choose (matchKey i)
  have h (i : Fin 8) : ((f i).val < m ↔ i.val < m) ∧ y (f i) = x i :=
    Classical.choose_spec (matchKey i)
  have inj : Function.Injective f := by
    intro i j he
    apply unique i j
    · rw [← (h i).1,← (h j).1,he]
    · rw [← (h i).2,← (h j).2,he]
  exact ⟨Equiv.ofBijective f inj.bijective_of_finite,h⟩

namespace Orders

variable {U V : Shore} {a : Fin 2}

theorem match_rows (L : Orders U V a) (A : Fin 8 → ℕ)
    (first : Finset.univ.image (firstSix L.x) =
      Finset.univ.image (fun i : Fin 6 => (A (i.castAdd 2) : K)))
    (last : (A 6 : K) = 1 ∧ (A 7 : K) = -1) :
    ∃ e : Equiv.Perm (Fin 8), ∀ i, ((e i).val < 6 ↔ i.val < 6) ∧ (A (e i) : K) = L.x i := by
  apply tagged_permutation 6 L.x (fun i => (A i : K))
  · intro i j hi hx
    have tag : parity (L.rows i).val = parity (L.rows j).val := by
      simp only [L.row_tag,hi]
    have addr : keyResidue (L.rows i).val = keyResidue (L.rows j).val := by
      rw [L.physical_row,L.physical_row,hx]
    apply L.rows.injective
    apply Subtype.ext
    calc
      _ = site (parity (L.rows i).val) (keyResidue (L.rows i).val) := by rw [site_of_coord]
      _ = site (parity (L.rows j).val) (keyResidue (L.rows j).val) := by rw [tag,addr]
      _ = _ := by rw [site_of_coord]
  · intro i
    by_cases hi : i.val < 6
    · have h : L.x i ∈ Finset.univ.image (firstSix L.x) :=
        Finset.mem_image.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,congrArg L.x (Fin.ext rfl)⟩
      rw [first] at h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact ⟨j.castAdd 2,iff_of_true j.isLt hi,hj⟩
    · have tail : i = 6 ∨ i = 7 := by omega
      rcases tail with rfl | rfl
      · exact ⟨6,Iff.rfl,last.1.trans L.dyad.1.symm⟩
      · exact ⟨7,Iff.rfl,last.2.trans L.dyad.2.symm⟩

end Orders

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
