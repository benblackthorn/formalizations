module

public import ConductorDescent.SmallNorm.PentagonStrips

/-!
# Choosing the coordinates of a pentagon

The two test letters have the same fifth power. The seventh
roots then index all possible pentagons at that thirty-fifth
power. Avoiding seventh power one also covers punctures.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {w v a : ℂ} {D X : Multiset ℂ} {four : Bool}

/-- A full pentagon or one missing a seventh root. -/
structure TestedBlock (a : ℂ) (X : Multiset ℂ) : Prop where
  part : PartialBlock 5 a X
  hit : ∀ x : ℂ, x ^ 5 = a ^ 5 → x ^ 7 ≠ 1 → x ∈ X

theorem tested_full (na : a ≠ 0) : TestedBlock a (cycleBag 5 a) :=
  ⟨full_block (by decide) na, fun _ eq _ => cycle_mem (by decide) na eq⟩

theorem tested_puncture (ha : a ∈ roots 7) : TestedBlock a (puncture 5 a) := by
  have na := letter_ne_zero (by decide : 7 ≠ 0) ha
  refine ⟨punctured_block na, fun x eq miss => ?_⟩
  have ne : x ≠ a := fun h => miss (h.symm ▸ ha)
  exact (Multiset.mem_erase_of_ne ne).mpr (cycle_mem (by decide) na eq)

/-- Two letters at which to compare the moment. -/
structure Probe (w v : ℂ) : Prop where
  left : w ≠ 0
  right : v ≠ 0
  ne : w ≠ v
  same : w ^ 5 = v ^ 5
  first : w ^ 7 ≠ 1
  second : v ^ 7 ≠ 1

namespace Probe

variable (test : Probe w v)
include test

theorem ratio : w / v ∈ roots 5 := by
  change (w / v) ^ 5 = 1
  rw [div_pow, test.same, div_self (pow_ne_zero _ test.right)]

theorem reverse : Probe v⁻¹ w⁻¹ :=
  ⟨inv_ne_zero test.right, inv_ne_zero test.left, fun h => test.ne (inv_inj.mp h).symm,
    by rw [inv_pow, inv_pow, test.same], by rw [inv_pow]; exact inv_ne_one.mpr test.second,
    by rw [inv_pow]; exact inv_ne_one.mpr test.first⟩

theorem power : w ^ 35 = v ^ 35 := by
  change w ^ (5 * 7) = v ^ (5 * 7)
  rw [pow_mul, pow_mul, test.same]

theorem site_pair (block : TestedBlock a X) (F : SevenFrame D four)
    (same : a ^ 35 = w ^ 35) :
    ∃ i, (w * F.label i) ^ 5 = a ^ 5 ∧ w * F.label i ∈ X ∧ v * F.label i ∈ X := by
  let u := a ^ 5 / w ^ 5
  have root : u ∈ roots 7 := by
    change (a ^ 5 / w ^ 5) ^ 7 = 1
    rw [div_pow, ← pow_mul, ← pow_mul, same, div_self (pow_ne_zero _ test.left)]
  obtain ⟨i, hi⟩ := F.cover _ (letter_pow (j := 3) root)
  have eq : (F.label i) ^ 5 = u := by
    rw [hi, ← pow_mul, show 3 * 5 = 7 * 2 + 1 from rfl, pow_succ, pow_mul,
      show u ^ 7 = 1 from root, one_pow, one_mul]
  have h : (w * F.label i) ^ 5 = a ^ 5 := by
    rw [mul_pow, eq]
    exact mul_div_cancel₀ _ (pow_ne_zero _ test.left)
  refine ⟨i, h, block.hit _ h ?_, block.hit _ ?_ ?_⟩
  · rw [mul_pow, show F.label i ^ 7 = 1 from F.root i, mul_one]
    exact test.first
  · rw [mul_pow, ← test.same, ← mul_pow, h]
  rw [mul_pow, show F.label i ^ 7 = 1 from F.root i, mul_one]
  exact test.second

variable {G : Type u} [CommGroup G] {B : G → ℂ} {Y : Multiset G}

theorem read (block : TestedBlock a (Y.map B)) (F : SevenFrame D four)
    (same : a ^ 35 = w ^ 35) :
    ∃ i, (w * F.label i) ^ 5 = a ^ 5 ∧ ∃ t : G, t ≠ 1 ∧ ∀ j,
      strip B D Y w v (F.step j) = t ^ mark four (i + j) ∧
      strip B D Y w v (F.step j)⁻¹ = t ^ mark four (i - j) := by
  obtain ⟨i, hi, left, right⟩ := test.site_pair block F same
  obtain ⟨t, nt, read⟩ := read_strip F.legal test.left test.right test.ne block.part
    (F.root i) left right
  refine ⟨i, hi, t, nt, fun j => ?_⟩
  have inv : (F.step j)⁻¹ ∈ roots 7 := (invPhase ⟨_, F.move j⟩).2
  rw [read _ (F.move j), read _ inv, F.add, F.sub, ← F.count, ← F.count,
    zpow_natCast, zpow_natCast]
  exact ⟨rfl, rfl⟩

end Probe

end ConductorDescent.SmallNorm
