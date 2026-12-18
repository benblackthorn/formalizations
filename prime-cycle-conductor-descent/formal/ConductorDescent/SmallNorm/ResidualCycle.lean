module

public import ConductorDescent.SmallNorm.LagValues
public import ConductorDescent.SmallNorm.ForcedCycle
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.Interval.ListCycles

/-!
# Residue after one forced base cycle

An overlapping block forces a base q-cycle. When three q-cycles
cannot fit, the residual value is either zero or the qth power of
the multiplier of a second cycle. Retain the remaining cycles in
the latter case.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {t : G}

/-- The two alternatives after removing one forced cycle. -/
@[expose]
def Residue (k q : ℕ) (X : Multiset ℂ) (z : ℂ) : Prop :=
  ∃ a : ℂ, a ^ q = 1 ∧ ∃ Y, X = cycleBag q a + Y ∧
    (z = 0 ∨ ∃ b ∈ roots k, z = b ^ q ∧ ∃ Z, Cycles k Z ∧ Y = cycleBag q b + Z)

theorem Residue.letter {X : Multiset ℂ} {z : ℂ} (h : Residue k q X z) :
    z = 0 ∨ z ∈ roots k := by
  obtain ⟨_, _, _, _, zero | ⟨b, hb, rfl, _⟩⟩ := h
  · exact .inl zero
  exact .inr (letter_pow hb)

theorem forced_residue (hk : 0 < k) (pair : (A, B) ∈ legendrePairs k G) (qp : q.Prime)
    (split : Cycles k (rowBag (correctedList A B t)))
    (block : ∃ a : ℂ, q ≤ powerCount q a (rowBag A) ∨ q ≤ powerCount q a (rowBag B))
    (size : 2 * (Fintype.card G + 1) < k.minFac * (2 * q + 2 - Fintype.card G))
    (few : 2 * (Fintype.card G + 1) < 3 * q + k.minFac)
    (diff : 2 * (Fintype.card G + 1) ≠ 3 * q) :
    Residue k q (rowBag (correctedList A B t)) (lagValue q 1 A B t) := by
  obtain ⟨a, base, Y, rest, form⟩ := (base_or_few hk qp split).resolve_right (by
    intro bound
    obtain ⟨z, large⟩ := block
    have low : 2 * q + 2 - Fintype.card G ≤ powerCount q 1 (rowBag (correctedList A B t)) := by
      rw [corrected_count]
      have := overlap_bound hk.ne' (A := A) pair.1 q z t
      have := overlap_bound hk.ne' (A := B) pair.2.1 q z t
      omega
    rw [corrected_length] at bound
    exact size.not_ge ((Nat.mul_le_mul_left k.minFac low).trans bound))
  have nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qp.ne_zero
  refine ⟨a, base, Y, form, ?_⟩
  have shape := congrArg Multiset.card form
  rw [corrected_length, Multiset.card_add, card_cycleBag] at shape
  rw [lagValue, form, Multiset.map_add, Multiset.sum_add, collapse qp, base, mul_one,
    Nat.cast_one, add_div, div_self nz, add_sub_cancel_left]
  rcases extract_cycle rest q with ⟨b, hb, Z, tail, eq⟩ | absent
  · have len := congrArg Multiset.card eq
    rw [Multiset.card_add, card_cycleBag] at len
    have zero := retained qp tail (fun R rem h => no_short_cycles rem (by omega) (by omega))
    right
    exact ⟨b, hb, by rw [eq, Multiset.map_add, Multiset.sum_add, zero, add_zero,
      collapse qp, mul_div_cancel_left₀ _ nz], Z, tail, eq⟩
  have zero := absent.powered (u := q)
    (fun _ rp _ ne => (Nat.coprime_primes qp rp).mpr ne.symm)
  exact .inl (by rw [zero, zero_div])

end ConductorDescent.SmallNorm
