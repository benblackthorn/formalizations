module

public import ConductorDescent.Statements.Families
import ConductorDescent.Interval.Parameters
import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Normalization
import ConductorDescent.Interval.Restart
import ConductorDescent.Interval.Signs
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Int.Interval

/-!
# Counting descriptions of circles

Count first over the starting pairs of one circle, then over the collection
of circles. The starting pair is part of a description, but a choice of cycle
partitions is not. The count also holds when there are no descriptions.
-/

public section

namespace ConductorDescent

open Boundary

universe u

namespace Interval

/-- Count disjoint fibres of a common size over a finite index set. -/
theorem encard_fibres {X Y : Type*} {s : Set X} {t : Set Y} {m : ℕ}
    (ht : t.Finite) (f : X → Y) (maps : Set.MapsTo f s t)
    (size : ∀ y ∈ t, {x ∈ s | f x = y}.encard = ↑m) :
    s.encard = ↑m * t.encard := by
  let F := fun y => {x ∈ s | f x = y}
  have decomp : s = ⋃ y ∈ t, F y := by
    ext x
    simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨f x, maps h, h, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have disjoint : t.PairwiseDisjoint F := by
    intro y _ z _ h
    exact Set.disjoint_left.mpr fun _ hx hx' => h (hx.2.symm.trans hx'.2)
  rw [decomp, ht.encard_biUnion disjoint, finsum_mem_eq_finite_toFinset_sum _ ht]
  calc
    _ = ∑ _y ∈ ht.toFinset, (↑m : ℕ∞) :=
      Finset.sum_congr rfl fun y hy => size y (ht.mem_toFinset.mp hy)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ht.encard_eq_coe_toFinset_card, mul_comm]

variable {p k : ℕ} {G : Type u} [Group G] [Fintype G]

private theorem assignments_finite (hp : 0 < p) : (successfulAssignments p G).Finite := by
  have rows : {W : G → ℂ | ∀ x, W x ∈ roots p}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_of_encard_eq_coe (encard_roots hp)
  have heights : {u : G → ℤ | ∀ x, u x ∈ Set.Icc (-1) 1}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine ((rows.prod rows).prod (heights.prod heights)).subset ?_
  rintro ⟨P, U⟩ h
  exact ⟨⟨h.1.1.1, h.1.1.2.1⟩, fun x => (assignment_bounds h x).1,
    fun x => (assignment_bounds h x).2⟩

private theorem circle_points (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) {C : Set (OrderedRows G)} (h : C ∈ circles p G) :
    (C ∩ normalizedPairs k G).encard = ↑k := by
  obtain ⟨⟨P, U⟩, hs, rfl⟩ := h
  obtain ⟨inj, iff⟩ := circle_parameters k p G (by omega) hk.pos
    (least ▸ Nat.minFac_dvd k) n P U (consecutive hs)
  have sub : roots k ⊆ {z : ℂ | ‖z‖ = 1} :=
    fun _ hz => Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  have inter : circle P U ∩ normalizedPairs k G = rephase P U '' roots k := by
    ext Q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hQ⟩
      exact ⟨z, (iff z hz).mp hQ, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sub hz, rfl⟩, (iff z (sub hz)).mpr hz⟩
  exact (congrArg Set.encard inter).trans ((inj.mono sub).encard_image.trans
    (encard_roots (by omega)))

/-- Alphabet inclusion preserves every right-lag condition and both row sums. -/
theorem normalized_mono (dvd : p ∣ k) : normalizedPairs p G ⊆ normalizedPairs k G := by
  rintro P ⟨⟨ha, hb, lag⟩, s, t⟩
  exact ⟨⟨fun x => letter_of_dvd dvd (ha x), fun x => letter_of_dvd dvd (hb x), lag⟩, s, t⟩

/-- Each fixed circle contributes exactly k points over the larger alphabet
and k minus p points beyond the smaller one. -/
theorem points_per_circle (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (C : Set (OrderedRows G)) (h : C ∈ circles p G) :
    (C ∩ normalizedPairs k G).encard = ↑k ∧
      (C ∩ (normalizedPairs k G \ normalizedPairs p G)).encard = ↑(k - p) := by
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have dvd : p ∣ k := least ▸ Nat.minFac_dvd k
  have large := circle_points hk least lo n h
  have small := circle_points pp.one_lt pp.minFac_eq.symm lo n h
  have incl : C ∩ normalizedPairs p G ⊆ C ∩ normalizedPairs k G :=
    fun _ hq => ⟨hq.1, normalized_mono dvd hq.2⟩
  have diff : C ∩ (normalizedPairs k G \ normalizedPairs p G) =
      (C ∩ normalizedPairs k G) \ (C ∩ normalizedPairs p G) := by
    ext Q
    exact ⟨fun ⟨c, a, b⟩ => ⟨⟨c, a⟩, fun q => b q.2⟩, fun ⟨⟨c, a⟩, b⟩ =>
      ⟨c, a, fun q => b ⟨c, q⟩⟩⟩
  refine ⟨large, ?_⟩
  rw [diff, Set.encard_sdiff incl (Set.finite_of_encard_eq_coe small),
    large, small, ENat.natCast_sub]

private theorem starts_and_signs (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (C : Set (OrderedRows G)) (h : C ∈ circles p G) :
    (C ∩ normalizedPairs p G).encard = ↑p ∧
    ∀ P ∈ C ∩ normalizedPairs p G, ∃ U : SiteHeights G, U ≠ -U ∧
      {V : SiteHeights G | (P, V) ∈ successfulAssignments p G ∧ circle P V = C} = {U, -U} := by
  refine ⟨circle_points pp.one_lt pp.minFac_eq.symm lo n h, ?_⟩
  obtain ⟨⟨P, U⟩, hs, rfl⟩ := h
  intro Q hq
  obtain ⟨new, eq⟩ := restart pp lo n hs hq
  refine ⟨U, (signed_descriptions pp new).1, ?_⟩
  dsimp only
  rw [← eq]
  exact (signed_descriptions pp new).2

private theorem descriptions_per_circle (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (C : Set (OrderedRows G)) (h : C ∈ circles p G) :
    {s ∈ successfulAssignments p G | circle s.1 s.2 = C}.encard = ↑(2 * p) := by
  obtain ⟨size, signs⟩ := starts_and_signs pp lo n C h
  rw [Nat.cast_mul, ← size]
  apply encard_fibres (Set.finite_of_encard_eq_coe size) Prod.fst
  · rintro ⟨P, U⟩ ⟨hs, rfl⟩
    have start : P ∈ circle P U :=
      ⟨1, norm_one, by simp [rephase]⟩
    exact ⟨start, hs.1⟩
  · intro P hp
    obtain ⟨U, ne, eq⟩ := signs P hp
    have fibre : {s ∈ {s ∈ successfulAssignments p G | circle s.1 s.2 = C} | s.1 = P} =
        Prod.mk P '' {V : SiteHeights G | (P, V) ∈ successfulAssignments p G ∧ circle P V = C} := by
      ext ⟨Q, V⟩
      constructor
      · rintro ⟨hs, rfl⟩
        exact ⟨V, hs, rfl⟩
      · rintro ⟨W, hs, he⟩
        cases he
        exact ⟨hs, rfl⟩
    rw [fibre, eq, Function.Injective.encard_image (Prod.mk_right_injective P), Set.encard_pair ne]
    rfl

end Interval

open ConductorDescent.Interval

/-- A circle has `p` starting pairs and two simultaneous signs at each.
Counting successful assignments to sites therefore counts each circle `2p` times. -/
theorem count_circles :
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → 11 ≤ p → Fintype.card G = 4 * p - 1 →
    (successfulAssignments p G).Finite ∧ (circles p G).Finite ∧
    (∀ C ∈ circles p G, (C ∩ normalizedPairs p G).encard = ↑p ∧
      ∀ P ∈ C ∩ normalizedPairs p G, ∃ U : SiteHeights G, U ≠ -U ∧
        {V : SiteHeights G | (P, V) ∈ successfulAssignments p G ∧ circle P V = C} = {U, -U}) ∧
    (successfulAssignments p G).encard = ↑(2 * p) * (circles p G).encard := by
  intro p G _ _ pp lo n
  have fin := assignments_finite (G := G) pp.pos
  let f (s : OrderedRows G × SiteHeights G) := circle s.1 s.2
  have images : (circles p G).Finite := fin.image f
  exact ⟨fin, images, starts_and_signs pp lo n,
    encard_fibres images f (Set.mapsTo_image f _) (descriptions_per_circle pp lo n)⟩

end ConductorDescent
