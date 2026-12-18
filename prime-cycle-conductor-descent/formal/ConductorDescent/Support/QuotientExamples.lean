module

public import ConductorDescent.Statements.TwoConsequences
public import ConductorDescent.Statements.FirstExamples
import ConductorDescent.Support.TwoBlocks
import ConductorDescent.ShortSums.LagExamples
import ConductorDescent.Boundary.Roots

/-!
# Two-block tests at five sites

The two antecedents about the projected counts cannot hold together.
One pair of triples tests reflection, another tests the pooled count.
-/

public section

namespace ConductorDescent.Examples

open Boundary Finset
open scoped Classical

local notation "Five" => CyclicTime 5

private theorem cardFive : Fintype.card Five = 5 := by
  rw [Fintype.card_multiplicative, ZMod.card]

private theorem oddFive : Odd (Fintype.card Five) := by rw [cardFive]; decide

/-- Here commutativity supplies solvability. -/
theorem five_quotient :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ∃ π : (Five →* Multiplicative (ZMod ℓ)), Function.Surjective π :=
  prime_time_quotient Five (by rw [cardFive]; decide) oddFive (fun _ => inferInstance)

/-- Zero and its two neighbours. -/
def near (i : Fin 3) : Five := Multiplicative.ofAdd (![0, 1, 4] i)
/-- Zero and the sites two steps away. -/
def far (i : Fin 3) : Five := Multiplicative.ofAdd (![0, 2, 3] i)

private theorem near_inj : Function.Injective near := by
  change ∀ i j, near i = near j → i = j
  decide +kernel

private theorem far_inj : Function.Injective far := by
  change ∀ i j, far i = far j → i = j
  decide +kernel

local notation "ρ" => MonoidHom.id Five
local notation "Near" => (fun x => x ∈ Set.range near)
local notation "Far" => (fun x => x ∈ Set.range far)

/-- The two parametrizations agree after reflection of the quotient. -/
theorem five_matched :
    projectedOverlap ρ Near 1 = projectedOverlap ρ (fun x => x ∈ Set.range (near ∘ Neg.neg)) 1 := by
  have inj : Function.Injective (near ∘ Neg.neg) := near_inj.comp neg_injective
  have h := two_counts Five 5 3 (by decide) (by decide) (by decide) oddFive
    ρ Function.surjective_id near _ near_inj inj
  have eq (i : Fin 3) : (near i).toAdd + (near (-i)).toAdd = 0 := by
    revert i
    decide +kernel
  exact ((h.1 (Or.inl ⟨0, eq⟩)).2 1 (by decide)).2

/-- Use the pooled count of three at all nonzero lags to compute the sum over fibre one. -/
theorem five_pooled :
    projectedOverlap ρ Near 1 + projectedOverlap ρ Far 1 = 3 := by
  have h := two_counts Five 5 3 (by decide) (by decide) (by decide) oddFive
    ρ Function.surjective_id near far near_inj far_inj
  have pool : ∀ t : Five, t ≠ 1 → rightCount Near t + rightCount Far t = 3 := by
    simp only [rightCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_range]
    decide +kernel
  have size : Nat.card (ρ).ker = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
    decide +kernel
  exact (h.2 pool 1 (by decide)).1.trans (by rw [size, mul_one])

private theorem separate_at_five (a : Fin 5 → ℕ)
    (h : ∀ i, 15 ∣ a i * 3 ∨ 15 ∣ (a i - 1) * 3) :
    ∃ F U, SeparateBlocks 3 F U ∧
      rowOfFive (root 15) a = fun x => F x + root 15 * U x := by
  let ξ := root 15
  let prim : IsPrimitiveRoot ξ 15 := root_primitive 15 (by decide)
  let A := rowOfFive ξ a
  let F (x : Five) := if 15 ∣ a x.toAdd * 3 then A x else 0
  let U (x : Five) := if 15 ∣ a x.toAdd * 3 then 0 else ξ ^ (a x.toAdd - 1)
  have power (n : ℕ) (d : 15 ∣ n * 3) : (ξ ^ n) ^ 3 = 1 := by
    rw [← pow_mul, prim.pow_eq_one_iff_dvd]
    exact d
  refine ⟨F, U, ?_, ?_⟩
  · intro x
    by_cases hd : 15 ∣ a x.toAdd * 3
    · left
      simp only [F, U, hd, ↓reduceIte]
      exact ⟨power _ hd, trivial⟩
    right
    simp only [F, U, hd, ↓reduceIte]
    exact ⟨trivial, power _ ((h x.toAdd).resolve_left hd)⟩
  · funext x
    change A x = F x + ξ * U x
    unfold F U
    by_cases hd : 15 ∣ a x.toAdd * 3
    · rw [ite_eq_left hd, ite_eq_left hd, mul_zero, add_zero]
    have pos : 0 < a x.toAdd := Nat.pos_of_ne_zero fun e => hd (by rw [e, zero_mul]; simp)
    rw [ite_eq_right hd, ite_eq_right hd, zero_add, ← pow_succ', Nat.sub_add_cancel pos]
    rfl

/-- At the first right lag the list splits even though the second lag fails. -/
theorem five_cancel :
    ∃ F U L V : (Five → ℂ), SeparateBlocks 3 F U ∧ SeparateBlocks 3 L V ∧
      blockCrossing F U (Multiplicative.ofAdd 1) +
        blockCrossing L V (Multiplicative.ofAdd 1) = 0 := by
  have prim := root_primitive 15 (by decide)
  have ne : root 15 ^ 3 ≠ 1 := by rw [ne_eq, prim.pow_eq_one_iff_dvd]; decide
  obtain ⟨F, U, f, a⟩ := separate_at_five ![5, 1, 6, 11, 10] (by decide +kernel)
  obtain ⟨L, V, g, b⟩ := separate_at_five ![5, 6, 10, 1, 11] (by decide +kernel)
  have h := (example_lags_at_five _ prim).2.2.2.2.2.2.2.1
  rw [a, b] at h
  refine ⟨F, U, L, V, f, g, ?_⟩
  exact two_crossings Five 15 3 (by decide) (by decide) (by decide) (by decide) _
    prim.pow_eq_one ne F U L V f g false _ (fun _ => h)

end ConductorDescent.Examples
