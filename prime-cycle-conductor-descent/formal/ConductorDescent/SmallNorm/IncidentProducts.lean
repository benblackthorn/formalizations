module

public import ConductorDescent.SmallNorm.ThirteenSupply
import ConductorDescent.SmallNorm.PowerPeriods
import ConductorDescent.SmallNorm.LargeCycleLabels
import ConductorDescent.Interval.PowerImages

/-!
# Products between three pentagons and the seventh roots

Ratios from different pentagons are counted by their two fifth powers.
At a fixed lag each site outside the pentagon labels can add at most
two products, incoming and outgoing. To contribute a new fifth power
from a sixty-fifth root, it must share a sixty-fifth power with a
pentagon. This power distinguishes the eligible outside sites.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ} {U : Finset ℂ}

omit [Group G] in
private theorem outside (eq : rowBag B = seventhBag S + Y) (x : G)
    (out : B x ^ 5 ∉ powerImage 5 Y) : B x ^ 7 = 1 := by
  have mem : B x ∈ rowBag B := Multiset.mem_map_of_mem _ (mem_univ_val _)
  rw [eq] at mem
  have hit := (Multiset.mem_add.mp mem).resolve_right fun h =>
    out (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ h))
  exact seventh_letters (dvd_refl 7) _ _ hit

omit [Group G] in
private theorem incident_count (eq : rowBag B = seventhBag S + Y) :
    (incident B (powerImage 5 Y)).card ≤ ((powerImage 5 Y).image (· ^ 13)).card := by
  refine card_le_card_of_injOn (fun x => B x ^ 65) (fun _ h => (mem_filter.mp h).2.2) ?_
  intro x hx y hy same
  have l := (mem_filter.mp hx).2.1
  have r := (mem_filter.mp hy).2.1
  have val : B x = B y := Interval.equal_powers (by decide : Nat.Coprime 7 65)
    (by decide) ((outside eq _ l).trans (outside eq _ r).symm) same
  have zero : powerCount 5 (B x ^ 5) Y = 0 := Multiset.count_eq_zero.mpr
    fun h => l (Multiset.mem_toFinset.mpr h)
  have one : powerCount 5 (B x ^ 5) (rowBag B) ≤ 1 := by
    rw [eq, powerCount_add, zero, add_zero]
    exact Multiset.nodup_iff_count_le_one.mp (seventh_distinct S (by decide : Nat.Coprime 7 5)) _
  rw [power_sites] at one
  exact card_le_one.mp one _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    _ (mem_filter.mpr ⟨mem_univ _, by rw [val]⟩)

omit [Group G] in
private theorem slots (few : U.card ≤ 3) (bound : (incident B U).card ≤ (U.image (· ^ 13)).card) :
    (aligned U).card + 2 * (incident B U).card ≤ 9 := by
  by_cases many : 1 < (U.image (· ^ 13)).card
  · have := aligned_few few many
    have := card_image_le (s := U) (f := fun x => x ^ 13)
    omega
  have low : (aligned U).card ≤ 6 := by
    apply (card_filter_le _ _).trans
    rw [offDiag_card, ← Nat.mul_sub_one]
    exact Nat.mul_le_mul few (show U.card - 1 ≤ 2 by omega)
  omega

private theorem covered (hk : 0 < k) (row : IsRow k B) (t : G)
    (other : ∀ x, B x ^ 5 ∉ U → B x ^ 7 = 1)
    (bound : (aligned U).card + 2 * (incident B U).card ≤ 9) : Supply B t := by
  let f := fun x => (B x * star (B (x * t))) ^ 5
  let D := incident B U
  let P := (aligned U).image (fun z => z.1 / z.2)
  let L := D.image f
  let R := D.image (fun y => f (y * t⁻¹))
  let E := insert 1 (P ∪ (L ∪ R))
  have small : E.card ≤ 10 := by
    have l : L.card ≤ (incident B U).card := card_image_le
    have r : R.card ≤ (incident B U).card := card_image_le
    have p : P.card ≤ (aligned U).card := card_image_le
    have := card_union_le P (L ∪ R)
    have := card_union_le L R
    exact (card_insert_le _ _).trans (by omega)
  refine ⟨E, small, mem_insert_self _ _, ?_⟩
  intro x hit
  have same : B x ^ 65 = B (x * t) ^ 65 := by
    rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow,
      div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero hk.ne' (row _)))] at hit
    exact hit
  have inside (y) (h : B y ^ 5 ∈ U) : B y ^ 65 ∈ U.image (· ^ 13) :=
    mem_image.mpr ⟨_, h, by rw [← pow_mul]⟩
  have base : (B x * star (B (x * t))) ^ 5 = B x ^ 5 / B (x * t) ^ 5 := by
    rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow]
  change f x ∈ E
  simp only [E, mem_insert, mem_union]
  by_cases l : B x ^ 5 ∈ U
  · by_cases r : B (x * t) ^ 5 ∈ U
    · by_cases e : B x ^ 5 = B (x * t) ^ 5
      · left
        exact base.trans (by rw [e, div_self (pow_ne_zero _ (letter_ne_zero hk.ne' (row _)))])
      exact .inr (.inl (mem_image.mpr ⟨(_, _), mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨l, r, e⟩, by dsimp; rw [← pow_mul, ← pow_mul]; exact same⟩, base.symm⟩))
    have mem : x * t ∈ D := mem_filter.mpr ⟨mem_univ _, r, same ▸ inside x l⟩
    exact .inr (.inr (.inr (mem_image.mpr ⟨_, mem, by rw [mul_inv_cancel_right]⟩)))
  by_cases r : B (x * t) ^ 5 ∈ U
  · have mem : x ∈ D := mem_filter.mpr ⟨mem_univ _, l, same.symm ▸ inside _ r⟩
    exact .inr (.inr (.inl (mem_image.mpr ⟨x, mem, rfl⟩)))
  have e : B x = B (x * t) := Interval.equal_powers (by decide : Nat.Coprime 7 65)
    (by decide) ((other x l).trans (other _ r).symm) same
  exact .inl (base.trans (by rw [e, div_self (pow_ne_zero _ (letter_ne_zero hk.ne' (row _)))]))

/-- At most three pentagon labels together with any subset of the
seventh roots give at most ten possible fifth powers in the cycle. -/
theorem incident_supply (hk : 0 < k) (row : IsRow k B)
    (eq : rowBag B = seventhBag S + Y) (few : (powerImage 5 Y).card ≤ 3) (t : G) :
    Supply B t :=
  covered hk row t (outside eq) (slots few (incident_count eq))

end ConductorDescent.SmallNorm
