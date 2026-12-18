module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.Eleven.Wave
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.Test

/-!
# Conjugate systems on the same group
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}

theorem Wave.inverse (h : Wave k q A B W) (t : G) : W t⁻¹ = star (W t) := by
  by_cases e : t = 1
  · rw [e, inv_one, h.zero, star_zero]
  apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast h.prime.ne_zero)
  have eq := congrArg star (h.formula t e)
  rw [star_mul', star_natCast] at eq
  rw [← h.formula _ (inv_ne_one.mpr e), ← eq, powered_lag, powered_lag,
    autocorrelation_inverse, autocorrelation_inverse,
    star_add, star_add, star_ofNat]

theorem Wave.npos (h : Wave k q A B W) (cop : n.Coprime k) : 0 < n := by
  by_contra! bad
  have e : n = 0 := by omega
  rw [e, Nat.coprime_zero_left] at cop
  have three : 3 ∣ k := by rw [h.least]; exact Nat.minFac_dvd k
  exact (by decide : ¬3 ∣ 1) (cop ▸ three)

theorem Wave.transfer (h : Wave k q A B W) (cop : n.Coprime k) {t : G} (ne : t ≠ 1) :
    ((rowBag (correctedList A B t)).map (· ^ (q * n))).sum = (q : ℂ) * W t ^ n := by
  let X := (rowBag (correctedList A B t)).map (· ^ q)
  have row : IsRow k (correctedList A B t) := corrected_row (P := (A, B)) h.pair.1 h.pair.2.1 t
  have legal : AllLetters k X := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    exact letter_pow (letters_rowBag _ row _ ha)
  have form : (rowBag (correctedList A B t)).map (· ^ (q * n)) = X.map (· ^ n) := by
    simp only [X, Multiset.map_map, Function.comp_def, pow_mul]
  rw [form]
  have eq : X.sum = q * W t := h.formula _ ne
  rcases h.term t with miss | letter
  · rw [miss, zero_pow (h.npos cop).ne', mul_zero]
    rw [miss, mul_zero] at eq
    exact (equal_powers h.odd.pos legal (Y := 0) (by simp [AllLetters])
      (by simpa using eq) cop).trans (by simp)
  have valid : AllLetters k (Multiset.replicate q (W t)) := by
    intro z hz
    rw [(Multiset.mem_replicate.mp hz).2]
    exact letter
  rw [equal_powers h.odd.pos legal valid (by simpa [nsmul_eq_mul] using eq) cop]
  simp [nsmul_eq_mul]

theorem Wave.transformed (h : Wave k q A B W) (cop : n.Coprime k) :
    ∑ t, W t ^ n = 0 := by
  have nz := (h.npos cop).ne'
  let S := univ.filter (fun x => W x ≠ 0)
  let X := S.val.map W
  have valid : AllLetters k X := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hz
    exact (h.term t).resolve_left (mem_filter.mp ht).2
  have eq : X.sum = 0 := by
    change ∑ t ∈ S, W t = 0
    rw [← h.total]
    exact sum_subset (filter_subset _ _) fun x hx miss => by
      by_contra ne
      exact miss (mem_filter.mpr ⟨hx,ne⟩)
  have zero := equal_powers h.odd.pos valid (Y := 0) (by simp [AllLetters])
    (by simpa using eq) cop
  simp only [X,Multiset.map_map,Function.comp_def,Multiset.map_zero,Multiset.sum_zero] at zero
  suffices (∑ t ∈ S, W t ^ n) = ∑ t, W t ^ n from this.symm.trans zero
  apply sum_subset (filter_subset _ _)
  intro t ht miss
  have e : W t = 0 := Classical.byContradiction fun ne => miss (mem_filter.mpr ⟨ht,ne⟩)
  rw [e,zero_pow nz]

end ConductorDescent.Interval.Small.ElevenSites
