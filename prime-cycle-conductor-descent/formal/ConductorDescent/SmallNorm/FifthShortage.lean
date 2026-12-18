module

public import ConductorDescent.SmallNorm.PrimeChanges
import ConductorDescent.SmallNorm.PuncturedCycles
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.Interval.TriangleLists
import ConductorDescent.SmallNorm.Labels

/-!
# A constraint on four simultaneous lag tests

If the five-block gives five different labels then the base count
is at most six. Requiring eight units of score for each nontrivial
fifth root then leaves exactly one surplus position. The product
would force it to be another occurrence of the base label.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ} {t : G}

theorem lag_count_le (hk : 0 < k) (row : IsRow k A) (prime : (Fintype.card G).Prime)
    (ne : t ≠ 1) (varied : 2 ≤ (powerImage m (rowBag A)).card) :
    powerCount m 1 (products t A) + (powerImage m (rowBag A)).card ≤ Fintype.card G := by
  have change : ¬ Confined m A := by
    intro fixed
    have low : (powerImage m (rowBag A)).card ≤ 1 := by
      apply card_le_one.mpr
      intro z hz w hw
      rw [powerImage, rowBag, Multiset.map_map] at hz hw
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hw)
      exact fixed x y
    omega
  let R := fun x => A x * star (A (x * t))
  let S := univ.filter fun x => ¬ R x ^ m = 1
  have sub : powerImage m (rowBag A) ⊆ S.image (fun x => A x ^ m) := by
    intro z hz
    obtain ⟨x, hx, diff⟩ := outgoing prime ne change hz
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, hx⟩
    dsimp only [R]
    rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow, hx]
    exact div_ne_one_of_ne diff.symm
  have size := (card_le_card sub).trans card_image_le
  have total := card_filter_add_card_filter_not (s := univ) fun x => R x ^ m = 1
  rw [card_univ] at total
  change powerCount m 1 (rowBag R) + _ ≤ _
  rw [powerCount_row, ← card_filter]
  exact (Nat.add_le_add_left size _).trans_eq total

private theorem fifth_shortage {X : Multiset ℂ} (size : X.card = 11) (prod : X.prod = 1)
    (few : X.count 1 ≤ 6) (score : ∀ z : ℂ, z ^ 5 = 1 → z ≠ 1 →
      8 ≤ X.count 1 + 2 * X.count z) : False := by
  let d := X.count 1
  let m := (9 - d) / 2
  let T := puncture 5 1
  have add : (1 : ℂ) ::ₘ T = cycleBag 5 1 := recover_puncture (by decide) _
  have cnt (z : ℂ) : T.count z + (if z = 1 then 1 else 0) =
      if z ^ 5 = 1 then 1 else 0 := by
    rw [← Multiset.count_cons, add, Triangles.cycle_multiplicity (by decide) one_ne_zero,
      one_pow]
  have base : T.count 1 = 0 := by simpa using cnt 1
  have sub : Multiset.replicate d 1 + m • T ≤ X := by
    apply Multiset.le_iff_count.mpr
    intro z
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_nsmul]
    by_cases one : z = 1
    · simp [one, base, d]
    rw [ite_eq_right (Ne.symm one), zero_add]
    have rest := cnt z
    rw [ite_eq_right one, add_zero] at rest
    by_cases full : z ^ 5 = 1
    · rw [rest, ite_eq_left full, mul_one]
      have bound := score z full one
      dsimp only [m, d]
      omega
    rw [rest, ite_eq_right full, mul_zero]
    exact Nat.zero_le _
  obtain ⟨Y, eq⟩ := exists_add_of_le sub
  have four : T.card = 4 := puncture_card (by decide) _
  rw [eq, Multiset.card_add, Multiset.card_add, Multiset.card_replicate,
    Multiset.card_nsmul, four] at size
  have one : m = 1 := by dsimp only [m, d] at *; omega
  have last : Y.card = 1 := by dsimp only [m, d] at *; omega
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.mp last
  have unit : T.prod = 1 := by
    simpa using (congrArg Multiset.prod add).trans (odd_cycle_product (by decide) _)
  rw [one, one_smul] at eq
  rw [eq, Multiset.prod_add, Multiset.prod_add, Multiset.prod_replicate,
    one_pow, unit, one_mul, one_mul, Multiset.prod_singleton] at prod
  have count := congrArg (Multiset.count 1) eq
  simp only [Multiset.count_add, Multiset.count_replicate, ite_true, base, prod,
    Multiset.count_singleton_self, d] at count
  omega

theorem fifth_lag_shortage (hk : 0 < k) (row : IsRow k A) (size : Fintype.card G = 11)
    (ne : t ≠ 1) (first : Three k 3 3 5 (rowBag A))
    (score : ∀ z : ℂ, z ^ 5 = 1 → z ≠ 1 →
      8 ≤ powerCount 21 1 (products t A) + 2 * powerCount 21 z (products t A)) : False := by
  have high : 5 ≤ (powerImage 21 (rowBag A)).card := by
    obtain ⟨_, _, _, _, ⟨_, _, _, _, a, ha, rfl⟩, eq⟩ := first
    have sub : cycleBag 5 a ≤ rowBag A := by rw [eq]; exact le_add_self.trans le_add_self
    have bound := card_le_card (labels_mono 21 sub)
    rwa [labels_exact hk ha (by decide) (by decide)] at bound
  have count := lag_count_le hk row (by rw [size]; decide) ne ((by decide : 2 ≤ 5).trans high)
  apply fifth_shortage (X := (products t A).map (· ^ 21)) _ _ (by
    change powerCount 21 1 (products t A) ≤ _
    omega) score
  · rw [Multiset.card_map]
    exact (card_rowBag _).trans size
  rw [products, rowBag, Multiset.map_map]
  change (∏ x, (A x * star (A (x * t))) ^ 21) = 1
  rw [prod_pow, row_product hk row, one_pow]

end ConductorDescent.SmallNorm
