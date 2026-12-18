module

public import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Interval.PowerImages

/-!
# Fifth powers in a shifted thirteen-cycle

A thirteen-cycle whose common thirteenth power is a fifth root
consists of sixty-fifth roots. Count possible fifth powers in the
second row at a fixed lag, including one for the corrections.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k j : ℕ} {G : Type u} [Group G] [Fintype G] {B : G → ℂ}

/-- A set of at most ten fifth powers covering all eligible products
of a row and the two corrections. -/
@[expose]
def Supply (B : G → ℂ) (t : G) : Prop :=
  ∃ E : Finset ℂ, E.card ≤ 10 ∧ 1 ∈ E ∧ ∀ x : G, (B x * star (B (x * t))) ^ 65 = 1 →
    (B x * star (B (x * t))) ^ 5 ∈ E

/-- Raising a possible fifth power to a power prime to thirteen
distinguishes it from every other possibility. -/
theorem supply_of_labels (hk : 0 < k) (row : IsRow k B) (cop : Nat.Coprime 13 j)
    (few : (powerImage (5 * j) (rowBag B)).card ≤ 3) (t : G) : Supply B t := by
  let f := fun x => B x * star (B (x * t))
  let E := insert 1 ((univ.filter fun x => f x ^ 65 = 1).image fun x => f x ^ 5)
  let T := insert 1 (ratios (powerImage (5 * j) (rowBag B)))
  have low : T.card ≤ 7 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (ratios_bound few))
  have lift (z : ℂ) (hz : z ∈ E) : z ^ 13 = 1 ∧ z ^ j ∈ T := by
    rcases mem_insert.mp hz with rfl | other
    · exact ⟨one_pow _, by rw [one_pow]; exact mem_insert_self _ _⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp other
    rw [← pow_mul, ← pow_mul]
    exact ⟨(mem_filter.mp hx).2, mem_insert.mpr (ratio_hit hk row x (x * t) _)⟩
  have size : E.card ≤ T.card := card_le_card_of_injOn (· ^ j)
    (fun z hz => (lift z hz).2) (fun z hz w hw eq =>
      Interval.equal_powers cop (by decide) ((lift z hz).1.trans (lift w hw).1.symm) eq)
  exact ⟨E, by omega, mem_insert_self _ _, fun x h =>
    mem_insert_of_mem (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)⟩

/-- Directed pairs of distinct fifth powers that can enter the same
sixty-fifth-power class. -/
@[expose]
noncomputable def aligned (U : Finset ℂ) : Finset (ℂ × ℂ) :=
  U.offDiag.filter fun e => e.1 ^ 13 = e.2 ^ 13

/-- Sites outside the given labels that can meet one of them. -/
@[expose]
noncomputable def incident (B : G → ℂ) (U : Finset ℂ) : Finset G :=
  univ.filter fun x => B x ^ 5 ∉ U ∧ B x ^ 65 ∈ U.image (· ^ 13)

/-- If at most three labels span multiple classes, a starting label
has at most one distinct partner in its own class. -/
theorem aligned_few {U : Finset ℂ} (few : U.card ≤ 3)
    (many : 1 < (U.image (· ^ 13)).card) : (aligned U).card ≤ 3 := by
  refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans few
  · exact fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).1
  rintro ⟨x, y⟩ l ⟨a, z⟩ r eq
  change x = a at eq
  subst a
  obtain ⟨l, ly⟩ := mem_filter.mp l
  obtain ⟨r, rz⟩ := mem_filter.mp r
  obtain ⟨hx, hy, xy⟩ := mem_offDiag.mp l
  obtain ⟨_, hz, xz⟩ := mem_offDiag.mp r
  by_cases e : y = z
  · rw [e]
  have all : ({x, y, z} : Finset ℂ) = U := eq_of_subset_of_card_le
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    (by simp [xy, xz, e]; exact few)
  apply (many.not_ge _).elim
  rw [← all]
  change x ^ 13 = y ^ 13 at ly
  change x ^ 13 = z ^ 13 at rz
  simp [← ly, ← rz]

end ConductorDescent.SmallNorm
