module

public import ConductorDescent.SmallNorm.RatioTotals
public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.SmallNorm.PuncturedCycles
import ConductorDescent.SmallNorm.BlockFamilies

/-!
# Opposite parities at a seventh root

Choose a nonidentity seventh root avoiding both ratios of the common
fifth powers on the two pentagons. The full seven contributes seven, and crossings occur
in equal numbers in opposite directions. In the punctured row every
block except the last pentagon contributes a multiple of four.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k : ℕ} {X C : Multiset ℂ} {z b : ℂ}

private theorem away (a b : ℂ) : ∃ z ∈ roots 7, z ≠ 1 ∧ a / b ≠ z ∧ b / a ≠ z := by
  let D : Finset ℂ := {1, a / b, b / a}
  have cap : D.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  have outside : ¬ (cycleBag 7 1).toFinset ⊆ D := by
    intro sub
    have h := (card_le_card sub).trans cap
    rw [Multiset.toFinset_card_of_nodup (full_block (by decide) one_ne_zero).1,
      card_cycleBag] at h
    omega
  obtain ⟨z, hz, ne⟩ := not_subset.mp outside
  have pow := cycle_power (by decide : Nat.Prime 7) (Multiset.mem_toFinset.mp hz)
  rw [one_pow] at pow
  simp only [D, mem_insert, mem_singleton, not_or] at ne
  exact ⟨z, pow, ne.1, Ne.symm ne.2.1, Ne.symm ne.2.2⟩

/-- The odd count is available regardless of the relative phases. -/
theorem odd_pentagons (hk : 0 < k) (first : Three k 5 5 7 X) :
    ∃ z ∈ roots 7, z ≠ 1 ∧ ¬ 2 ∣ links 5 z X X := by
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, rfl⟩ := first
  obtain ⟨z, hz, ne, ab, ba⟩ := away (a ^ 5) (b ^ 5)
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have cop : Nat.Coprime 7 5 := by decide
  have na := letter_ne_zero hk.ne' ha
  have nb := letter_ne_zero hk.ne' hb
  have nz := letter_ne_zero sp.ne_zero hz
  have no (x : ℂ) (nx : x ≠ 0) : x ^ 5 / x ^ 5 ≠ z := by
    rw [div_self (pow_ne_zero _ nx)]
    exact ne.symm
  refine ⟨z, hz, ne, ?_⟩
  simp only [links_left, links_right, links_empty fp na na nz (no _ na),
    links_empty fp nb nb nz (no _ nb), links_empty fp na nb nz ab, links_empty fp nb na nz ba,
    links_mixed hk fp sp cop na hc hz, links_mixed hk fp sp cop nb hc hz,
    links_full hk sp cop hc hz]
  omega

private theorem four (legal : AllLetters 7 C) (z : ℂ) (Y : Multiset ℂ) :
    4 ∣ links 5 z (punctures 5 C) Y := by
  induction C using Multiset.induction_on with
  | empty => simp [punctures, links]
  | cons x C ih =>
    rw [punctures_cons, links_left]
    refine dvd_add ?_ (ih (fun y hy => legal y (Multiset.mem_cons_of_mem hy)))
    have fp : Nat.Prime 5 := by decide
    have nz := letter_ne_zero (by decide : 7 ≠ 0) (legal x (Multiset.mem_cons_self _ _))
    rw [links_block (punctured_block nz) (dvd_refl _), puncture_card fp]
    exact Nat.dvd_mul_right _ _

theorem even_punctures (legal : AllLetters 7 C) (nb : b ≠ 0)
    (nz : z ≠ 0) (ne : z ≠ 1) (eq : X = punctures 5 C + cycleBag 5 b) :
    2 ∣ links 5 z X X := by
  have no : b ^ 5 / b ^ 5 ≠ z := by rw [div_self (pow_ne_zero _ nb)]; exact ne.symm
  rw [eq, links_left, links_right _ _ (cycleBag 5 b), links_empty (by decide) nb nb nz no,
    links_reverse nz _ (cycleBag 5 b), add_zero]
  exact dvd_trans (by decide : 2 ∣ 4) (dvd_add (four legal _ _) (four legal _ _))

end ConductorDescent.SmallNorm
