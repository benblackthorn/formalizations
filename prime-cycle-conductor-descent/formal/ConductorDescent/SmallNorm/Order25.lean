module

public import ConductorDescent.SmallNorm.Order25Rows
import ConductorDescent.SmallNorm.Order25Weights
import ConductorDescent.Interval.ListCycles

/-!
# No vanishing row at twenty-five sites and least prime seven

Choose a nonbase label whose occurrences count a single rectangle.
At thirteen the total is divisible by three. At seventeen and nineteen
it is at most forty-eight. The endpoint sizes exclude both possibilities.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {v : Fin r → ℕ} {S T : Finset G}

private theorem rectangle (n : Fintype.card G = 25) (dis : Disjoint S T)
    (choice : q = 13 ∨ q = 17 ∨ q = 19)
    (small : q = 13 → ¬ 3 ∣ S.card * T.card) (big : 17 ≤ q → 48 < S.card * T.card)
    (hits : ∀ t : G, t ≠ 1 → (q = 13 → cuts S T t = 1 ∨ cuts S T t = 4) ∧
      (17 ≤ q → cuts S T t ≤ 2)) : False := by
  classical
  let U := (univ : Finset G).erase 1
  have size : U.card = 24 := by simp [U, n]
  by_cases e : q = 13
  · have eq (t : G) (ht : t ∈ U) : cuts S T t = 1 + 3 * (cuts S T t / 3) := by
      have := (hits t (mem_erase.mp ht).1).1 e
      omega
    have h := sum_congr (s₁ := U) rfl eq
    rw [sum_add_distrib, sum_const, size, smul_eq_mul, ← Finset.mul_sum] at h
    apply small e
    rw [← cuts_off dis, h]
    exact dvd_add (by decide) (dvd_mul_right _ _)
  have large : 17 ≤ q := by omega
  have h := sum_le_card_nsmul U (cuts S T) 2 (fun t ht => (hits t (mem_erase.mp ht).1).2 large)
  rw [size, smul_eq_mul, cuts_off dis] at h
  exact (big large).not_ge h

omit [Group G] in
private theorem select_edge (hk : 0 < k) (L : PowerPartition 77 A widths25)
    (R : PowerPartition 77 B v) (bounds : EdgeBounds25 v)
    (qp : q.Prime) (choice : q = 13 ∨ q = 17 ∨ q = 19)
    {a : ℂ} (ha : a ∈ roots k) (cop : q.Coprime 77)
    (hit : powerImage 77 (cycleBag q a) ⊆ insert 1 ((edges 3 r).image (edgeRatio L R))) :
    ∃ c ∈ powerImage 77 (cycleBag q a), c ≠ 1 ∧ ∃ e ∈ edges 3 r, e ∉ exceptions25 v q ∧
      edgeRatio L R e = c ∧ ∀ d ∈ edges 3 r, edgeRatio L R d = c → d = e := by
  let W := powerImage 77 (cycleBag q a)
  have len : W.card = q := labels_exact hk ha qp cop
  have low : q - 1 ≤ (W.erase 1).card := by
    by_cases one : 1 ∈ W
    · rw [card_erase_of_mem one, len]
    rw [erase_eq_of_notMem one, len]
    omega
  have cover : W.erase 1 ⊆ (edges 3 r).image (edgeRatio L R) :=
    fun _ h => (mem_insert.mp (hit (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  obtain ⟨c, hc, good⟩ := light_fiber _ (exceptions25 v q) _ cover
    ((bounds.2 q choice).trans_le (Nat.mul_le_mul_left 2 low))
  exact ⟨c, (mem_erase.mp hc).2, (mem_erase.mp hc).1, good⟩

private theorem impossible (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 25)
    (pair : (A, B) ∈ legendrePairs k G) (L : PowerPartition 77 A widths25)
    (R : PowerPartition 77 B v) (bounds : EdgeBounds25 v) : False := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, nu⟩ := exists_ne (1 : G)
  let D := insert 1 ((edges 3 r).image (edgeRatio L R))
  have cap : D.card ≤ 19 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans bounds.1))
  have cyc (t : G) (ne : t ≠ 1) := Interval.corrected_cycles ho least
    (.inr (.inr ⟨le_rfl, by omega⟩)) pair ne
  have len (t : G) : (rowBag (correctedList A B t)).card = 52 := by rw [corrected_length, n]
  have cover (t : G) := cover_edges ho.pos pair.1 pair.2.1 L R t
  obtain ⟨q, qp, large, cop, a, ha, sub⟩ := outside_cycle least (cyc u nu) (len u)
  have hit := (labels_mono 77 sub).trans (cover u)
  have choice := outside_prime ho.pos qp large ha cap hit
  obtain ⟨c, mem, ne, e, he, good, ratio, unique⟩ :=
    select_edge ho.pos L R bounds qp choice ha cop hit
  obtain ⟨S, T, dis, sizes, at_lag⟩ := edge_cuts ho.pos pair.1 pair.2.1 L R he ne ratio unique
  have tests : (S.card ≤ 7 ∨ T.card ≤ 7) ∧ (q = 13 → ¬3 ∣ S.card * T.card) ∧
      (17 ≤ q → 48 < S.card * T.card) := by
    by_contra bad
    exact good (mem_filter.mpr ⟨he, by rw [← sizes]; exact bad⟩)
  refine rectangle n dis choice tests.2.1 tests.2.2 ?_
  intro t ht
  have count := cuts_sizes S T t
  rw [← at_lag]
  exact outside_count ho.pos least qp large ha cap hit mem (cyc t ht) (cover t) (len t)
    (by rw [at_lag]; omega)

/-- The two remaining companion choices at twenty-five are both impossible. -/
theorem seven_at_25 (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 25)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  obtain ⟨first, a, ha, S, part, Y, rest, eq⟩ := seven_partitions ho least (by omega) pair zero
  have size := card_rowBag A
  have h : Three k 7 7 11 (rowBag A) := by
    rcases first with h | h | h | h
    · have e := h.2
      rwa [size, n] at e
    all_goals omega
  obtain ⟨L⟩ := first25 h
  obtain ⟨r, v, bounds, ⟨R⟩⟩ := second25 n part rest eq
  exact impossible ho least n (phase_second ho.pos pair ha) L R bounds

end ConductorDescent.SmallNorm
