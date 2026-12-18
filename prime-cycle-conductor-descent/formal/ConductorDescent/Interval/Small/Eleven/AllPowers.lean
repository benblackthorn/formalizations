module

public import ConductorDescent.Interval.Small.Eleven.Zero
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.SmallNorm.PentadBounds

/-!
# Powering signed rows by exponents coprime to 105
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ}


theorem prime_pair (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 11) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (qp : q.Prime) (cop : q.Coprime 105) :
    ((fun x => A x ^ q),(fun x => B x ^ q)) ∈ legendrePairs k G := by
  by_cases two : q = 2
  · subst q
    exact Time.Ten.power_pair ho.pos pair ho.coprime_two_left
  have large : 11 ≤ q := by
    by_contra! small
    have test : ∀ i : Fin 11, i.val.Prime → i.val.Coprime 105 → i.val = 2 := by decide
    exact two (test ⟨_,small⟩ qp cop)
  obtain ⟨W,h⟩ := wave ho least size pair sa sb qp large
  refine ⟨fun x => letter_pow (pair.1 x),fun x => letter_pow (pair.2.1 x),fun t ne => ?_⟩
  have lag := h.formula t ne
  rw [h.vanishes,mul_zero,powered_lag] at lag
  exact eq_neg_of_add_eq_zero_left lag

theorem power_pair (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 11) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (cop : n.Coprime 105) :
    ((fun x => A x ^ n),(fun x => B x ^ n)) ∈ legendrePairs k G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n = 1
    · simpa only [one,pow_one] using pair
    have hn : 0 < n := by
      by_contra! small
      rw [show n = 0 by omega] at cop
      contradiction
    obtain ⟨q,qp,r,dv⟩ := Nat.exists_prime_and_dvd one
    have sm : r < n := by
      rw [dv] at hn ⊢
      have pos : 0 < r := Nat.pos_of_mul_pos_left hn
      exact lt_mul_of_one_lt_left pos qp.one_lt
    have cr := cop.of_dvd_left (show r ∣ n from dv.symm ▸ dvd_mul_left _ _)
    have cq := cop.of_dvd_left (show q ∣ n from ⟨r,dv⟩)
    have step := prime_pair ho least size (ih r sm cr)
      (sign ho least size pair.1 sa cr) (sign ho least size pair.2.1 sb cr) qp cq
    simpa only [dv,Nat.mul_comm q r,pow_mul] using step

end ConductorDescent.Interval.Small.ElevenSites
