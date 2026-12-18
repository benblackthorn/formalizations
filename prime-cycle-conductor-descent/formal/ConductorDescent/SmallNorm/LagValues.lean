module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Boundary.Shortage
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Single residual values at inverse lags

After any prescribed base cycles have been removed, suppose each lag
contributes at most one more projected letter. Count the nonzero values.
On an odd group a value different from one also excludes its inverse lag
from the count of ones.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- A projected lag divided by the cycle length, less the prescribed
number of base cycles. -/
@[expose]
noncomputable def lagValue (q d : ℕ) (A B : G → ℂ) (t : G) : ℂ :=
  ((rowBag (correctedList A B t)).map (· ^ q)).sum / q - d

theorem inverse_value (q d : ℕ) (A B : G → ℂ) (t : G) :
    lagValue q d A B t⁻¹ = star (lagValue q d A B t) := by
  rw [lagValue, lagValue, powered_lag, powered_lag,
    autocorrelation_inverse, autocorrelation_inverse, star_sub,
    star_div₀, star_natCast, star_natCast, star_add, star_add, star_ofNat]

private theorem away [DecidableEq G] (odd : Odd (Fintype.card G))
    (q d : ℕ) (A B : G → ℂ) (t : G) (ne : t ≠ 1) (diff : lagValue q d A B t ≠ 1) :
    ((univ.erase 1).filter fun i => 1 = lagValue q d A B i).card + 2 ≤ Fintype.card G - 1 := by
  have distinct : t⁻¹ ≠ t := by
    intro eq
    have sq : t ^ 2 = 1 := by
      rw [pow_two]
      exact (congrArg (· * t) eq.symm).trans (inv_mul_cancel t)
    have cop : Nat.Coprime 2 (Fintype.card G) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
    exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
      (orderOf_dvd_of_pow_eq_one sq) orderOf_dvd_card))
  have ht : t ∈ univ.erase 1 := mem_erase.mpr ⟨ne, mem_univ _⟩
  have hu : t⁻¹ ∈ (univ.erase 1).erase t :=
    mem_erase.mpr ⟨distinct, mem_erase.mpr ⟨inv_ne_one.mpr ne, mem_univ _⟩⟩
  have sub : ((univ.erase 1).filter fun i => 1 = lagValue q d A B i) ⊆
      ((univ.erase 1).erase t).erase t⁻¹ := by
    intro i hi
    obtain ⟨mem, good⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem⟩⟩
    · intro same
      rw [same, inverse_value] at good
      exact diff (star_injective (good.symm.trans (star_one ℂ).symm))
    intro same
    exact diff (same ▸ good.symm)
  have bound := card_le_card sub
  rw [card_erase_of_mem hu, card_erase_of_mem ht, card_erase_of_mem (mem_univ _),
    card_univ] at bound
  have pos := card_pos.mpr (show ((univ.erase 1).erase t).Nonempty from ⟨_, hu⟩)
  rw [card_erase_of_mem ht, card_erase_of_mem (mem_univ _), card_univ] at pos
  omega

/-- Summing the residual values gives the total excess after removing
the prescribed number of base cycles at every nonidentity lag. -/
theorem lag_total [DecidableEq G] (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (qp : q.Prime) (d : ℕ) :
    let U := rowSum (fun i => A i ^ q)
    let V := rowSum (fun i => B i ^ q)
    (q : ℂ) * ((∑ t ∈ univ.erase 1, lagValue q d A B t) +
      (Fintype.card G - 1 : ℕ) * (d : ℂ)) = U * star U + V * star V - 2 := by
  have nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qp.ne_zero
  simp only [lagValue, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    nsmul_eq_mul, sub_add_cancel, Finset.mul_sum, mul_div_cancel₀ _ nz]
  rw [projected_identity hk hA hB q, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- Pool all residual letters and count the positions not contributing one. -/
theorem lag_values (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (odd : Odd (Fintype.card G)) (qp : q.Prime) (d : ℕ)
    (point : ∀ t : G, t ≠ 1 → lagValue q d A B t = 0 ∨ lagValue q d A B t ∈ roots k) :
    let U := rowSum (fun i => A i ^ q)
    let V := rowSum (fun i => B i ^ q)
    ∃ X : Multiset ℂ, AllLetters k X ∧ X.card ≤ Fintype.card G - 1 ∧
      (q : ℂ) * (X.sum + (Fintype.card G - 1 : ℕ) * (d : ℂ)) = U * star U + V * star V - 2 ∧
      (∀ t : G, t ≠ 1 → lagValue q d A B t ≠ 1 → X.count 1 + 2 ≤ Fintype.card G - 1) ∧
      ((∀ t : G, t ≠ 1 → lagValue q d A B t = 1) → X.sum = (Fintype.card G - 1 : ℕ)) := by
  classical
  let S := (univ : Finset G).erase 1
  let T := S.val.map (lagValue q d A B)
  let X := T.filter (· ≠ 0)
  have card : S.card = Fintype.card G - 1 := by simp [S]
  have count : X.count 1 = (S.filter fun t => 1 = lagValue q d A B t).card := by
    rw [show X = T.filter (· ≠ 0) from rfl, Multiset.count_filter, ite_eq_left one_ne_zero,
      show T = S.val.map (lagValue q d A B) from rfl, Multiset.count_map]
    rfl
  have sum : X.sum = ∑ t ∈ S, lagValue q d A B t := by
    change X.sum = T.sum
    have eq := congrArg Multiset.sum (Multiset.filter_add_not (· ≠ 0) T)
    rw [Multiset.sum_add, Multiset.sum_eq_zero (fun z hz =>
      not_not.mp (Multiset.mem_filter.mp hz).2), add_zero] at eq
    exact eq
  refine ⟨X, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨mem, ne⟩ := Multiset.mem_filter.mp hz
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp mem
    exact (point t (mem_erase.mp ht).1).resolve_left ne
  · have bound := Multiset.card_le_card (Multiset.filter_le (· ≠ 0) T)
    rwa [show T = S.val.map (lagValue q d A B) from rfl, Multiset.card_map,
      ← Finset.card_def, card] at bound
  · rw [sum]
    exact lag_total hk hA hB qp d
  · intro t ne diff
    rw [count]
    exact away odd q d A B t ne diff
  intro all
  rw [sum, sum_congr rfl (fun t ht => all t (mem_erase.mp ht).1), sum_const,
    card, nsmul_eq_mul, mul_one]

end ConductorDescent.SmallNorm
