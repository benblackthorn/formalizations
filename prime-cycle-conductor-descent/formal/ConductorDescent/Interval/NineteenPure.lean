module

public import ConductorDescent.Interval.NineteenConfinement
import ConductorDescent.Applications.PowerOfFiveCycles
import ConductorDescent.Applications.AlphabetReduction
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Projecting an all-pentagon splitting

When no mixed shift occurs, a single power map removes every
prime except five while preserving the vanishing identities.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B} {J : Layout k A B}

private theorem permitted (pack : Packing k X L) (all : ∀ p ∈ L, p = 5) :
    LengthCycles k (· = 5) X := by
  induction pack with
  | nil => exact .nil
  | @cons p a Y L pp pd ha tail ih =>
    exact .cons p a pp pd ha (all _ (by simp))
      (ih (fun q h => all q (List.mem_cons_of_mem _ h)))

theorem Layout.pure (J : Layout k A B) (pure : ¬ MixedLag k A B) :
    ∃ n : ℕ, (legendrePairs (5 ^ (n + 1)) G).Nonempty := by
  obtain ⟨n,u,hu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd J.pair.hk 5 (by decide)
  have cop := (Nat.prime_five.coprime_iff_not_dvd.mpr hu).symm
  have lift {W : G → ℂ} (row : IsRow k W) : IsRow (5 ^ n) (fun x => W x ^ u) := by
    intro x
    change (W x ^ u) ^ 5 ^ n = 1
    rw [← pow_mul, Nat.mul_comm, ← eq]
    exact row x
  have lags (t : G) (ne : t ≠ 1) :
      LengthCycles k (· = 5) (rowBag (correctedList A B t)) := by
    obtain ⟨L,pack⟩ := J.pair.lag ne
    rcases J.short_forms pack with five | both
    · exact permitted pack five.1
    exact (pure ⟨t,L,ne,pack,both.1⟩).elim
  have pair := projected_pair cop (lift J.pair.row) (lift J.pair.swap.row)
    (permitted J.fst.pack (by simp)) (permitted J.snd.pack (by simp)) lags
  exact ⟨n,_, legendrePairs_subset_of_dvd (Nat.pow_dvd_pow 5 (Nat.le_succ n)) pair.1⟩

end ConductorDescent.Interval.Nineteen
