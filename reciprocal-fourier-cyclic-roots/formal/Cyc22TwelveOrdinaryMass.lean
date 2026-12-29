module

public import Cyc22TwelveOrdinaryColour
public import Cyc22TwelveGauss
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

namespace Palette

/-- Residues assigned to the same palette point. -/
@[expose] def bin (i : Fin 6) : Finset K := Finset.univ.filter (fun x => shade x = i)
/-- Number of residues assigned to one palette point. -/
@[expose] def mass (i : Fin 6) : ℕ := (bin i).card

theorem bin_mem {x : K} {i : Fin 6} : x ∈ bin i ↔ shade x = i := by
  simp [bin]

theorem sum6 {A : Type*} [AddCommMonoid A] (f : Fin 6 → A) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp [Fin.sum_univ_succ]

theorem filtered (P : Fin 6 → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : K => P (shade x))).card =
      ∑ i : Fin 6, if P i then mass i else 0 := by
  calc
    _ = ∑ x : K, if P (shade x) then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [← Finset.sum_fiberwise' (Finset.univ : Finset K) shade
        (fun i => if P i then (1:ℕ) else 0)]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : P i <;> simp [h,mass,bin]

theorem weighted (f : Fin 6 → ℤ) (hf : (∑ x : K, (f (shade x) : ℂ)) = 0) :
    (∑ i : Fin 6, (mass i : ℤ) * f i) = 0 := by
  have eq : (∑ x : K, f (shade x)) = 0 := by
    exact_mod_cast hf
  rw [← Finset.sum_fiberwise' (Finset.univ : Finset K) shade f] at eq
  simpa only [Finset.sum_const,nsmul_eq_mul,mass,bin] using eq

theorem total_mass : (∑ i, mass i) = 11 := by
  simpa [K,ZMod.card] using (filtered (fun _ => True)).symm

theorem diagonal_mass : mass 0 + mass 3 = 4 := by
  have h := filtered (fun i => i = 0 ∨ i = 3)
  have he : Finset.univ.filter (fun x : K => shade x = 0 ∨ shade x = 3) = agree := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,diagonal]
  rw [he,agree_size,sum6] at h
  norm_num at h
  exact h.symm

theorem exceptional : mass 4 = 1 ∧ mass 5 = 1 := by
  have h : bin 4 = {0} := by ext; simp [bin_mem,fourth]
  have g : bin 5 = {1} := by ext; simp [bin_mem,fifth]
  simp [mass,h,g]

theorem first_mass : (∑ i, (mass i : ℤ) * left i) = 0 := by
  apply weighted
  simpa only [← left_read] using chi_sum

theorem second_mass : (∑ i, (mass i : ℤ) * right i) = 0 := by
  apply weighted
  simp only [← right_read]
  have hh := Equiv.sum_comp (Equiv.addRight (-1 : K)) chi
  change (∑ x : K, chi (x + -1)) = ∑ x : K, chi x at hh
  simpa only [sub_eq_add_neg,chi_sum] using hh

end Palette

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
