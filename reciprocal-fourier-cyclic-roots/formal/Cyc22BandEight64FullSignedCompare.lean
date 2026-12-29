module

public import Cyc22BandEight64FullSignedBank
import Cyc22DigitsLabel
public import Cyc22BandEight64FullSignedGauge
public import Cyc22BandEight64FullSignedPhysical
import Cyc22BandEight64NoHoleEqualMeanRankUpper
import Mathlib.Data.Fintype.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

open scoped BigOperators
open AdjFold.Twelve
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

variable {U V : Shore} {a : Fin 2}

/-- Match by residue together with the original column bit. The
same residue in opposite layers must give two different slots. -/
private theorem col_permutation (L : Orders U V a) (d : K) (hd : d ≠ 0) (B : Fin 8 → ℕ)
    (ep : evenSet (scaled L d) = evenSet (fun j => (B j : K)))
    (en : oddSet (scaled L d) = oddSet (fun j => (B j : K))) :
    ∃ f : Equiv.Perm (Fin 8), ∀ i, ((f i).val < 4 ↔ i.val < 4) ∧
      (B (f i) : K) = scaled L d i := by
  have pick (i : Fin 8) :
      ∃ j : Fin 8, (j.val < 4 ↔ i.val < 4) ∧ (B j : K) = scaled L d i := by
    refine Fin.addCases (m := 4) (n := 4) (fun k => ?_) (fun k => ?_) i
    · have h : scaled L d (k.castAdd 4) ∈ evenSet (scaled L d) :=
        Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      rw [ep] at h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact ⟨j.castAdd 4,iff_of_true j.isLt k.isLt,hj⟩
    · have h : scaled L d (Fin.natAdd 4 k) ∈ oddSet (scaled L d) :=
        Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      rw [en] at h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      have high (r : Fin 4) : ¬ (Fin.natAdd 4 r).val < 4 :=
        Nat.not_lt.mpr (Nat.le_add_right 4 r.val)
      exact ⟨Fin.natAdd 4 j,iff_of_false (high j) (high k),hj⟩
  let f (i : Fin 8) := Classical.choose (pick i)
  have hf (i : Fin 8) : ((f i).val < 4 ↔ i.val < 4) ∧ (B (f i) : K) = scaled L d i :=
    Classical.choose_spec (pick i)
  have inj : Function.Injective f := by
    intro i j eq
    apply scaled_inj L d hd i j
    · rw [← (hf i).1,← (hf j).1,eq]
    · rw [← (hf i).2,← (hf j).2,eq]
  exact ⟨Equiv.ofBijective f inj.bijective_of_finite,hf⟩

private theorem read_wave (L : Orders U V a) (q : C22ProjectiveRoot)
    (d : K) (hd : d ≠ 0) (i j : Fin 8) (m n : ℕ)
    (hr : (m : K) = L.x i) (hc : (n : K) = scaled L d j) :
    phase q (L.x i * L.w j) = (unitRoot L q d)^(m*n) := by
  have nz := mul_ne_zero L.step_ne hd
  have h : (n : K) * (L.step*d) = L.w j := by
    rw [hc,scaled,div_mul_cancel₀ _ nz]
  have ex : L.x i * L.w j = (((L.step*d).val*(m*n) : ℕ) : K) := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val,hr]
    rw [← h]
    ring
  rw [ex,unitRoot,← pow_mul (q.val^12) (L.step*d).val]
  exact phase_nat_mod (primitive q).pow_eq_one _

/-- Simultaneous row and column matching at the same primitive root.
The comparison preserves the original rank and both directions of
determinant vanishing regardless of the overlaps of the two layers. -/
theorem compare_bank (L : Orders U V a) (q : C22ProjectiveRoot) (d : K) (hd : d ≠ 0)
    (A B : Fin 8 → ℕ)
    (first : Finset.univ.image (firstSix L.x) =
      Finset.univ.image (fun i : Fin 6 => (A (i.castAdd 2) : K)))
    (last : (A 6 : K) = 1 ∧ (A 7 : K) = -1)
    (ep : evenSet (scaled L d) = evenSet (fun j => (B j : K)))
    (en : oddSet (scaled L d) = oddSet (fun j => (B j : K))) :
    ((L.signed q).det = 0 ↔ (bank (unitRoot L q d) A B).det = 0) ∧
      (L.signed q).rank = (bank (unitRoot L q d) A B).rank := by
  obtain ⟨e,he⟩ := L.match_rows A first last
  obtain ⟨f,hf⟩ := col_permutation L d hd B ep en
  let M := bank (unitRoot L q d) A B
  have ren : L.signed q = M.submatrix e f := by
    apply Matrix.ext
    intro i j
    rw [Orders.signed,Matrix.submatrix_apply,L.col_tag,
      read_wave L q d hd i j (A (e i)) (B (f j)) (he i).2 (hf j).2]
    dsimp only [M,bank]
    by_cases hi : i.val < 6
    · simp [(he i).1,hi]
    · by_cases hj : j.val < 4 <;> simp [(he i).1,(hf j).1,hi,hj,bit_zero,bit_one]
  have rank : (L.signed q).rank = M.rank := by rw [ren,Matrix.rank_submatrix]
  refine ⟨?_,rank⟩
  change (L.signed q).det = 0 ↔ M.det = 0
  rw [det_iff_rank_lt (L.signed q),det_iff_rank_lt M,rank]

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
