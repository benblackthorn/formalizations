module

public import ConductorDescent.Interval.Small.ElevenLag
import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Saturation of five labels at order eleven
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

variable {D : Finset ℂ}

private theorem uniform_coset (hk : 0 < k) (ha : a ∈ roots k)
    (eq : mass 5 D (cycleBag 7 a) = D.card) {y : ℂ} (hy : y ∈ D) :
    y ^ 7 = (a ^ 5) ^ 7 := by
  have le (x : ℂ) (_ : x ∈ D) : powerCount 5 x (cycleBag 7 a) ≤ 1 :=
    powerCount_other hk.ne' (by decide) (by decide) (by decide) x ha
  have at_y := (sum_eq_sum_iff_of_le le).mp (by simpa [mass] using eq) y hy
  rw [count_coprime hk ha (by decide) (by decide)] at at_y
  exact of_not_not fun h => by simp [h] at at_y

private theorem no_spill (full : mass 5 D X = X.card) (miss : z ∉ D) :
    powerCount 5 z X = 0 := by
  have lim := mass_le 5 (insert z D) X
  rw [mass, sum_insert miss, ← mass, full] at lim
  omega

theorem five_labels (hk : 0 < k) (lag : FourAtEleven k X)
    (size : D.card ≤ 5) (low : X.card ≤ mass 5 D X + 4) :
    D.card = 5 ∧ (∃ c ∈ roots k, ∀ y ∈ D, y ^ 7 = (c ^ 5) ^ 7) ∧
    ∀ y ∈ D, ∀ z ∉ D, z ^ 7 = y ^ 7 → powerCount 5 z X = 2 := by
  obtain ⟨a, _, b, _, c, hc, d, hd, rfl⟩ := lag
  have cap := mass_le 5 D (cycleBag 5 a + cycleBag 5 b)
  have sz : (cycleBag 5 a + cycleBag 5 b).card = 10 := by
    rw [Multiset.card_add, card_cycleBag, card_cycleBag]
  have bound (u : ℂ) (hu : u ∈ roots k) :
      mass 5 D (cycleBag 7 u) ≤ D.card := by
    have le (x : ℂ) (_ : x ∈ D) : powerCount 5 x (cycleBag 7 u) ≤ 1 :=
      powerCount_other hk.ne' (by decide) (by decide) (by decide) x hu
    simpa [mass] using sum_le_sum le
  have := bound _ hc
  have := bound _ hd
  rw [Multiset.card_add, sz, Multiset.card_add, card_cycleBag, card_cycleBag,
    mass_add, mass_add 5 D (cycleBag 7 c)] at low
  refine ⟨by omega, ⟨c, hc, fun _ hy => uniform_coset hk hc (by omega) hy⟩, ?_⟩
  intro y hy z miss eq
  have left := eq.trans (uniform_coset hk hc (by omega) hy)
  have right := eq.trans (uniform_coset hk hd (by omega) hy)
  rw [powerCount_add, no_spill (by omega) miss, powerCount_add,
    count_coprime hk hc (by decide) (by decide), count_coprime hk hd (by decide) (by decide),
    ite_eq_left left, ite_eq_left right]

theorem outside_two {Lg : Set (Multiset ℂ)} (hk : 0 < k) (lag : ∀ X ∈ Lg, FourAtEleven k X)
    (has : Lg.Nonempty) (size : D.card ≤ 5) (low : ∀ X ∈ Lg, X.card ≤ mass 5 D X + 4) :
    ∃ z : ℂ, z ≠ 0 ∧ z ≠ 1 ∧ ∀ X ∈ Lg, powerCount 5 z X = 2 := by
  obtain ⟨X, hx⟩ := has
  obtain ⟨five, ⟨c, hc, at_c⟩, _⟩ := five_labels hk (lag X hx) size (low X hx)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < D.card by omega)
  have at_y := at_c y hy
  have small : (insert (1 : ℂ) D).card < (powerImage 5 (cycleBag 7 c)).card := by
    rw [labels_exact hk hc (by decide) (by decide)]
    have := card_insert_le (1 : ℂ) D
    omega
  obtain ⟨z, hz, mz⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_insert, not_or] at mz
  have pz := (projected_member hk hc (by decide) (by decide)).mp hz
  have nz : z ≠ 0 := fun eq0 => pow_ne_zero 7 (pow_ne_zero 5 (letter_ne_zero hk.ne' hc))
    (by rw [← pz, eq0, zero_pow (by decide : (7 : ℕ) ≠ 0)])
  exact ⟨z, nz, mz.1, fun U h => (five_labels hk (lag U h) size (low U h)).2.2 y hy z mz.2
    (pz.trans at_y.symm)⟩

end ConductorDescent.Interval.Small
