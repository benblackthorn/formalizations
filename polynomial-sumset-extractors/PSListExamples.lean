module

public import PolynomialSums
import PSResults
import PSRare
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-! Ranks on binary cubes, lists selected from them and relations between gradients. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem cube_spread {k : ℕ} (hk : 4 ≤ k) :
    Spread k (Finset.univ : Finset (V k)) := by
  intro T _ hT
  have hsize : T.card ≤ 2 ^ spanDim (T : Set (V k)) := by
    calc
      T.card = Nat.card (T : Set (V k)) := by simp
      _ ≤ Nat.card (Submodule.span F (T : Set (V k))) :=
        Nat.card_mono (Set.toFinite _) Submodule.subset_span
      _ = 2 ^ spanDim (T : Set (V k)) := by
        rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]
        rfl
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hT.trans hsize)
  omega

private theorem square_le_rank {k C r : ℕ} (hk : 0 < k) (hC : C ≤ k)
    (h : k * k ^ 2 ≤ C * r) : k ^ 2 ≤ r :=
  Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right r hC)) hk

/-- For some k ≥ 4 the cubic evaluations on the full k-dimensional cube have rank at least k². -/
theorem evaluation_rank_applied :
    ∃ k : ℕ, 4 ≤ k ∧ k ^ 2 ≤ spanDim (Set.range (values (a := k) 3)) := by
  obtain ⟨C, _, rank⟩ := evaluation_rank 3 (by decide)
  let k := C + 4
  have bound := rank k k (by omega) Finset.univ (cube_size k).ge
  rw [pow_succ', Finset.coe_univ, Set.image_univ] at bound
  exact ⟨k, by omega, square_le_rank (by omega) (by omega) bound⟩

/-- A quarter of a sufficiently large cube still gives cubic evaluation rank at least k². -/
theorem spread_rank_applied :
    ∃ k : ℕ, 4 ≤ k ∧ ∃ T : Finset (V k), T.card = 2 ^ (k - 2) ∧
      k ^ 2 ≤ spanDim (values 3 '' (T : Set (V k))) := by
  obtain ⟨C, K, _, rank⟩ := spread_rank 3 (by decide)
  let k := K + C + 4
  have size : 2 ^ (k - 2) ≤ (Finset.univ : Finset (V k)).card := by
    rw [cube_size]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le k 2)
  obtain ⟨T, sub, hT⟩ := Finset.exists_subset_card_eq size
  have bound := rank k k (by omega) le_rfl Finset.univ (cube_spread (by omega)) T sub hT.ge
  exact ⟨k, by omega, T, hT, square_le_rank (by omega) (by omega) bound⟩

/-- With d = 3, one nonempty block gives rank greater than one on the retained half. -/
theorem block_rank_applied :
    ∃ k : ℕ, 300 ≤ k ∧ ∃ (T : Finset (V k)) (h : ℕ) (u : Forms k 1 h) (A : Finset (Fin k)),
      2 ^ (k - 1) ≤ T.card ∧ 0 < h ∧ 100 * h ≤ k ∧ 300 * A.card ≤ k ∧
      (∀ i b, ∀ p ∉ A, u i b p = 0) ∧ 1 < spanDim (products u '' (T : Set (V k))) := by
  obtain ⟨K, L, C, _, hL, _, blocks⟩ := block_rank 3 (by decide)
  let k := K + L + C + 300
  obtain ⟨T, h, u, A, _, hT, budget, _, small, support, rank⟩ :=
    blocks k k (by omega) le_rfl (Nat.le_self_pow (by decide) k) Finset.univ (cube_size k)
  have loss : 1 ≤ k / L := Nat.div_pos (by omega) hL
  have size : 2 ^ (k - k / L) ≤ T.card :=
    (Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le_sub_left loss k)).trans hT
  have bound : k ≤ C * spanDim (products u '' (T : Set (V k))) := by
    simpa only [Nat.reduceSub, pow_one] using rank T (Finset.Subset.refl T) size
  have large : 1 < spanDim (products u '' (T : Set (V k))) := by
    by_contra! low
    have := bound.trans (Nat.mul_le_mul_left C low)
    omega
  refine ⟨k, by omega, T, h, u, A, hT, ?_, ?_, small, support, large⟩
  · by_contra! empty
    apply large.not_ge
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin, Fintype.card_fin, Nat.eq_zero_of_le_zero empty]
    decide
  · simpa only [Nat.reduceSub, one_mul] using budget

/-- For q = 1 there are exponentially many qualifying lists on a full cube, and
every larger cube also has a list with admissible initial rows. -/
theorem selection_applied :
    ∃ k : ℕ, 100 ≤ k ∧
      2 ^ (k * k / 2) ≤ Nat.card {X : Fin k → V k //
        ∃ e : Fin (k / 100) ↪ Fin k, Admissible 3 k 1 (project e X)} ∧
      ∀ u : ℕ, let t := k + u
        ∃ (X : Fin t → V t) (e : Fin (t / 100) ↪ Fin t),
        Admissible 3 t 1 (project e X) := by
  obtain ⟨M, K, _, count⟩ := selection 3 (by decide)
  let k := K + M + 100
  have many (t : ℕ) (ht : k ≤ t) :
      2 ^ (t * t / 2) ≤ Nat.card {X : Fin t → V t //
        ∃ e : Fin (t / 100) ↪ Fin t, Admissible 3 t 1 (project e X)} := by
    have hq : M * 1 ≤ t ^ (3 - 1) :=
      le_trans (by omega : M * 1 ≤ t) (Nat.le_self_pow (by decide) t)
    have bound := count t t 1 (by omega) le_rfl (Nat.le_self_pow (by decide) t) le_rfl hq
      Finset.univ (cube_size t) (cube_spread (by omega))
    rw [Nat.mul_one] at bound
    simpa only [Finset.mem_univ, implies_true, true_and] using bound
  refine ⟨k, by omega, many k le_rfl, ?_⟩
  intro u t
  obtain ⟨⟨X, e, good⟩⟩ := (Nat.card_pos_iff.mp
    (lt_of_lt_of_le (Nat.pow_pos Nat.two_pos) (many t (Nat.le_add_right k u)))).1
  exact ⟨X, e, good⟩

private theorem selected_list (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ 100 ≤ k ∧ ∃ (X : Fin k → V k) (e : Fin (k / 100) ↪ Fin k),
      Admissible 3 k 1 (project e X) := by
  obtain ⟨N, hN, _, lists⟩ := selection_applied
  exact ⟨N + K, Nat.le_add_left K N, hN.trans (Nat.le_add_right N K), lists K⟩

private theorem tangent_zero {a : ℕ} (j : ℕ) (x : V a) : tangent j x 0 = 0 := by
  funext s
  simp [tangent]

/-- On admissible initial rows with q = 1, count the directions with zero tangent. -/
theorem direction_bound_applied :
    ∃ k : ℕ, 100 ≤ k ∧ ∃ (X : Fin k → V (k / 100)), Admissible 3 k 1 X ∧
      let count := Nat.card {Z : Fin k → V (k / 100) // ∀ i, tangent 2 (X i) (Z i) = 0}
      0 < count ∧ count ≤ 2 ^ (k * k / 20) := by
  obtain ⟨K, directions⟩ := direction_bound 3 (by decide)
  obtain ⟨k, large, hk, X, e, good⟩ := selected_list K
  have bound := directions k k 1 large le_rfl le_rfl
  rw [Nat.mul_one] at bound
  refine ⟨k, hk, project e X, good, ?_, ?_⟩
  · exact Nat.card_pos_iff.mpr ⟨⟨⟨0, fun i => tangent_zero 2 (project e X i)⟩⟩, inferInstance⟩
  · simpa only [Submodule.mem_bot] using bound (project e X) good ⊥ (by simp)

/-- On the two opposite corners of the four-cube, prescribe the gradient of the polynomial
with all coefficients equal to one. -/
theorem moment_bound_applied :
    let X : (Fin 2 → V 4) := ![0, 1]
    let R := grad (1 : Coeff 4 (3 + 1))
    let hits := Nat.card {f : Coeff 4 (3 + 1) // ∀ i, grad f (X i) = R (X i)}
    0 < hits ∧ hits * 2 ^ (4 * 2) ≤
      Fintype.card (Coeff 4 (3 + 1)) * Nat.card {Z : Fin 2 → V 4 // RelationAt 3 X Z} := by
  intro X R hits
  exact ⟨Nat.card_pos_iff.mpr ⟨⟨⟨1, fun _ => rfl⟩⟩, inferInstance⟩,
    moment_bound 3 (by decide) 4 2 X R⟩

/-- For q = 1, the selected coordinate embedding admits a list with the zero relation. -/
theorem relation_count_applied :
    ∃ k : ℕ, 100 ≤ k ∧ ∃ e : Fin (k / 100) ↪ Fin k,
      let count := Nat.card {p : (Fin k → V k) × (Fin k → V k) //
        Admissible 3 k 1 (project e p.1) ∧ RelationAt 3 p.1 p.2}
      0 < count ∧ count ≤ 2 ^ (k * k + k * k / 4) := by
  obtain ⟨K, relations⟩ := relation_count 3 (by decide)
  obtain ⟨k, large, hk, X, e, good⟩ := selected_list K
  have bound := relations k k 1 large le_rfl (Nat.le_self_pow (by decide) k) le_rfl
    (Nat.pow_pos (by omega)) e
  rw [Nat.mul_one] at bound
  refine ⟨k, hk, e, ?_, bound⟩
  refine Nat.card_pos_iff.mpr ⟨⟨⟨(X, 0), good, ?_⟩⟩, inferInstance⟩
  simp [RelationAt, tangent_zero]

end PolynomialSums.Examples
