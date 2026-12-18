module

public import ConductorDescent.Interval.Small.ElevenEnergy
public import ConductorDescent.Interval.Small.ElevenSupply
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# What a negative row forces at one lag
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

private theorem negative_label (n : Fintype.card G = 11)
    (h : Double k 5 7 A) : ∃ w, 6 ≤ powerCount 7 w (rowBag A) := by
  obtain ⟨_, _, a, _, b, _, eq⟩ := (h.minus (by omega)).2
  refine ⟨b ^ 7, ?_⟩
  rw [Assembly.completed, ← Multiset.singleton_add] at eq
  have unit := powerCount_le 7 (b ^ 7) {1}
  rw [Multiset.card_singleton] at unit
  have m := congrArg (powerCount 7 (b ^ 7)) eq
  rw [powerCount_add, powerCount_add, powerCount_cycle (by decide)] at m
  omega

private theorem lag_cost (hk : 0 < k) (lag : FourAtEleven k X)
    (many : 3 ≤ powerCount 7 1 X) :
    (powerCount 35 1 X + 21 ≤ 5 * powerCount 7 1 X) ∧
    ((∀ u ∈ roots k, cycleBag 7 u ≤ X → u ^ 35 = 1 → u ^ 7 = 1) →
      powerCount 35 1 X + 28 ≤ 5 * powerCount 7 1 X) ∧
    ((∀ u ∈ roots k, cycleBag 7 u ≤ X → u ^ 7 = 1) →
      powerCount 35 1 X + 56 ≤ 5 * powerCount 7 1 X) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := lag
  have one (v : ℂ) (hv : v ∈ roots k) :
      5 * powerCount 7 1 (cycleBag 5 v) = powerCount 35 1 (cycleBag 5 v) := by
    simpa only [one_pow] using kill_cycle hk (by decide : Nat.Prime 5)
      (by decide : Nat.Coprime 5 7) hv 1
  have ca := one a ha
  have cb := one b hb
  have la := powerCount_other hk.ne' (by decide : Nat.Prime 7) (by decide : Nat.Prime 5)
    (by decide) 1 ha
  have lb := powerCount_other hk.ne' (by decide : Nat.Prime 7) (by decide : Nat.Prime 5)
    (by decide) 1 hb
  simp only [powerCount_add, count_full (by decide : Nat.Prime 7) (dvd_refl 7),
    count_full (by decide : Nat.Prime 7) (by decide : 7 ∣ 35)] at many ⊢
  refine ⟨by split_ifs at * <;> omega, ?_, ?_⟩
  · intro strong
    have cl := strong c hc (le_self_add.trans le_add_self)
    have dl := strong d hd (le_add_self.trans le_add_self)
    split_ifs at * <;> first
      | omega
      | exact absurd (cl (by assumption)) (by assumption)
      | exact absurd (dl (by assumption)) (by assumption)
  intro all
  have := all c hc (le_self_add.trans le_add_self)
  have := all d hd (le_add_self.trans le_add_self)
  split_ifs at * <;> omega

variable [Group G]

theorem lag_lower (hk : 0 < k) (n : Fintype.card G = 11) (row : IsRow k A)
    (left : Double k 5 7 A) (t : G) (lag : FourAtEleven k (rowBag (correctedList A B t))) :
    let X := rowBag (correctedList A B t)
    (powerCount 35 1 X + 21 ≤ 5 * powerCount 7 1 X) ∧
    ((∀ z : ℂ, z ^ 5 = 1 → z ≠ 1 → (supply z (products t B)).card ≤ 3) →
      powerCount 35 1 X + 28 ≤ 5 * powerCount 7 1 X) ∧
    (IsRow k B → Double k 5 7 B → powerCount 35 1 X + 56 ≤ 5 * powerCount 7 1 X) := by
  obtain ⟨w, low⟩ := negative_label n left
  have many : 3 ≤ powerCount 7 1 (rowBag (correctedList A B t)) := by
    rw [corrected_count]
    have := overlap_bound hk.ne' row 7 w t
    omega
  obtain ⟨base, strong, all⟩ := lag_cost hk lag many
  refine ⟨base, fun bound => strong ?_, fun other right => all ?_⟩
  · intro u hu sub eq
    by_contra diff
    have := seven_needs hk hu t sub
    have := negative_supply hk n row left t (pow_ne_zero 7 (letter_ne_zero hk.ne' hu)) diff
    have := bound (u ^ 7) (by rw [← pow_mul]; exact eq) diff
    omega
  intro u hu sub
  by_contra diff
  have nz := pow_ne_zero 7 (letter_ne_zero hk.ne' hu)
  have := seven_needs hk hu t sub
  have := negative_supply hk n row left t nz diff
  have := negative_supply hk n other right t nz diff
  omega

end ConductorDescent.Interval.Small
