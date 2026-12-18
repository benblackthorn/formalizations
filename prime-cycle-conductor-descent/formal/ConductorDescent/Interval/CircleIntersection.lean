module

import ConductorDescent.Interval.CirclePowers
public import ConductorDescent.Statements.Families
import ConductorDescent.Interval.Parameters
import ConductorDescent.Interval.Signs
import ConductorDescent.Interval.Restart

/-!
# Two circles sharing a point off the prime alphabet

The two height vectors at an additional point are identical up to
one simultaneous sign. Shifting the starting pair to that point
then gives the same circle.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G]
  {P Q : OrderedRows G} {U V : SiteHeights G} {z w : ℂ}

private theorem read_step (pp : p.Prime) (left : (P, U) ∈ successfulAssignments p G)
    (right : (Q, V) ∈ successfulAssignments p G) (hz : z ≠ 0) (hw : w ≠ 0)
    (eq : ∀ x, z ^ U.1 x = w ^ V.1 x) :
    ∃ d : ℤ, d ∈ Set.Icc (-1) 1 ∧ z = w ^ d := by
  obtain ⟨x, y, _, step⟩ := (assignment_steps pp.one_lt left).1
  refine ⟨_, (assignment_span right x y).1, ?_⟩
  rw [zpow_sub₀ hw, ← eq, ← eq, ← zpow_sub₀ hz, step, zpow_one]

private theorem compare_sites {m n d : ℤ} (hk : 1 < k) (least : p = k.minFac)
    (lo : 11 ≤ p) (hz : z ∈ roots k) (ne : z ≠ 1) (link : w = z ^ d)
    (unit : d = 1 ∨ d = -1) (bm : m ∈ Set.Icc (-1) 1) (bn : n ∈ Set.Icc (-1) 1)
    (eq : z ^ m = w ^ n) : m = d * n := by
  rw [link, ← zpow_mul] at eq
  apply short_powers hk least hz ne _ eq
  obtain ⟨a, b⟩ := bm
  obtain ⟨c, e⟩ := bn
  rcases unit with rfl | rfl <;> omega

theorem intersection_sign (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (pp : p.Prime) (left : (P, U) ∈ successfulAssignments p G)
    (right : (Q, V) ∈ successfulAssignments p G)
    (hz : z ∈ roots k) (hw : w ≠ 0) (ne : z ^ p ≠ 1)
    (eq : rephase P U z = rephase Q V w) :
    U = V ∨ U = -V := by
  have l : ∀ x, (z ^ p) ^ U.1 x = (w ^ p) ^ V.1 x :=
    read_exponent left.1.1.1 right.1.1.1 (fun x => congrArg (fun R => R.1 x) eq)
  have r : ∀ x, (z ^ p) ^ U.2 x = (w ^ p) ^ V.2 x :=
    read_exponent left.1.1.2.1 right.1.1.2.1 (fun x => congrArg (fun R => R.2 x) eq)
  have nz := pow_ne_zero p (letter_ne_zero hk.ne_zero hz)
  have nw := pow_ne_zero p hw
  obtain ⟨d, bd, toW⟩ := read_step pp right left nw nz (fun x => (l x).symm)
  obtain ⟨e, _, toZ⟩ := read_step pp left right nz nw l
  have letter : z ^ p ∈ roots k := letter_pow hz
  have unit : d = 1 ∨ d = -1 := by
    have dn : d ≠ 0 := by
      intro h
      rw [h, zpow_zero] at toW
      exact ne (toZ.trans (by rw [toW, one_zpow]))
    obtain ⟨dl, du⟩ := bd
    omega
  have ll (x) := compare_sites hk least lo letter ne toW unit (assignment_bounds left x).1
    (assignment_bounds right x).1 (l x)
  have rr (x) := compare_sites hk least lo letter ne toW unit (assignment_bounds left x).2
    (assignment_bounds right x).2 (r x)
  rcases unit with rfl | rfl
  · exact .inl (Prod.ext (funext fun x => by simpa using ll x)
      (funext fun x => by simpa using rr x))
  · exact .inr (Prod.ext (funext fun x => by simpa using ll x)
      (funext fun x => by simpa using rr x))

theorem circles_meeting (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1)
    {C D : Set (OrderedRows G)} (hc : C ∈ circles p G) (hd : D ∈ circles p G)
    {R : OrderedRows G} (extra : R ∈ normalizedPairs k G \ normalizedPairs p G)
    (c : R ∈ C) (d : R ∈ D) : C = D := by
  obtain ⟨⟨P, U⟩, left, rfl⟩ := hc
  obtain ⟨⟨Q, V⟩, right, rfl⟩ := hd
  obtain ⟨z, hz, rfl⟩ := c
  obtain ⟨w, hw, eq⟩ := d
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have letter := (circle_parameters k p G (by omega) hk.pos
    (least ▸ Nat.minFac_dvd k) n P U (consecutive left)).2 z hz
  have non : z ^ p ≠ 1 := fun e => extra.2
    (((circle_parameters p p G pp.one_lt pp.pos dvd_rfl n P U (consecutive left)).2 z hz).mpr e)
  have sign := intersection_sign hk least lo pp left right (letter.mp extra.1)
    (unit_ne_zero hw) non eq.symm
  change circle P U = circle Q V
  rw [← circle_shift P U hz, ← circle_shift Q V hw, eq]
  rcases sign with rfl | rfl
  · rfl
  · exact negative_circle _ _

end ConductorDescent.Interval
