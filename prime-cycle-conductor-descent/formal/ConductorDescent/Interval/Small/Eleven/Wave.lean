module

public import ConductorDescent.Interval.Small.Eleven.Coefficient
public import ConductorDescent.Interval.Small.Eleven.Signs
import ConductorDescent.Applications.ProjectedEnergy

/-!
# The nonzero coefficients form an inverse-stable vanishing list
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


/-- A wave of sum zero giving the corrected qth-power sums divided by q off the identity. -/
structure Wave (k q : ℕ) (A B W : G → ℂ) : Prop where
  odd : Odd k
  least : 3 = k.minFac
  prime : q.Prime
  large : 11 ≤ q
  size : Fintype.card G = 11
  pair : (A,B) ∈ legendrePairs k G
  zero : W 1 = 0
  term : ∀ t, W t = 0 ∨ W t ∈ roots k
  total : ∑ t, W t = 0
  formula : ∀ t, t ≠ 1 →
    ((rowBag (correctedList A B t)).map (· ^ q)).sum = (q : ℂ) * W t

theorem coprime (qp : q.Prime) (large : 11 ≤ q) : q.Coprime 105 := by
  rw [show 105 = 3*(5*7) by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_primes qp (by decide)).mpr (by omega),
    (Nat.coprime_primes qp (by decide)).mpr (by omega),
    (Nat.coprime_primes qp (by decide)).mpr (by omega)⟩

theorem wave (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 11) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (qp : q.Prime) (large : 11 ≤ q) : ∃ W, Wave k q A B W := by
  have one (t : G) : ∃ x, (t = 1 → x = 0) ∧ (x = 0 ∨ x ∈ roots k) ∧
      (t ≠ 1 → ((rowBag (correctedList A B t)).map (· ^ q)).sum = (q : ℂ) * x) := by
    by_cases id : t = 1
    · exact ⟨0,fun _ => rfl,.inl rfl,fun ne => (ne id).elim⟩
    rcases coefficient ho qp large size pair id with van | ⟨x,hx,eq⟩
    · exact ⟨0,fun _ => rfl,.inl rfl,fun _ => by rw [mul_zero,van]⟩
    exact ⟨x,fun h => (id h).elim,.inr hx,fun _ => eq⟩
  choose W hs using one
  refine ⟨W,ho,least,qp,large,size,pair,(hs 1).1 rfl,fun t => (hs t).2.1,?_,
    fun t => (hs t).2.2⟩
  have unit {X : G → ℂ} (legal : IsRow k X) (s : rowSum X = -1 ∨ rowSum X = 1) :
      ‖rowSum (fun x => X x ^ q)‖ = 1 := by
    rcases sign ho least size legal s (coprime qp large) with m | m <;> simp [m]
  have eq := projected_identity ho.pos pair.1 pair.2.1 q
  rw [unit pair.1 sa,unit pair.2.1 sb] at eq
  have scaled := sum_congr (s₁ := univ.erase (1 : G)) rfl
    (fun t ht => (hs t).2.2 (mem_erase.mp ht).1)
  rw [eq,← mul_sum] at scaled
  rw [← add_sum_erase _ W (mem_univ 1),(hs 1).1 rfl,zero_add]
  apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast qp.ne_zero)
  rw [← scaled]
  norm_num

end ConductorDescent.Interval.Small.ElevenSites
