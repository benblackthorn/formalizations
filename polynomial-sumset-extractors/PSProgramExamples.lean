module

public import PolynomialSums
import PSResults
import PSExtractionSign
import PSNonempty
import PSRare
import PSProgramsProofsBasic
import PSProgramsProofsCoordinate

/-! Coordinate and strong read-once programs for a cubic on eight times a square number of bits. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem root_bounds (r : ℕ) :
    (4 * r) ^ 2 ≤ (2 : ℕ).factorial * (8 * r ^ 2) ∧
    (2 : ℕ).factorial * (8 * r ^ 2) < (4 * r + 1) ^ 2 := by
  have eq : (4 * r) ^ 2 = (2 : ℕ).factorial * (8 * r ^ 2) := by
    rw [mul_pow, ← Nat.mul_assoc]
    rfl
  exact ⟨eq.le, eq.symm.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))⟩

private theorem avoid_both {α : Type} [Fintype α] [Nonempty α] {P Q : α → Prop}
    (hp : Rare P 2) (hq : Rare Q 2) : ∃ x, ¬ P x ∧ ¬ Q x := by
  have union : Rare (fun x => P x ∨ Q x) 1 := by
    simp only [Rare, Nat.card_eq_fintype_card] at hp hq ⊢
    have count := Fintype.card_subtype_or P Q
    omega
  obtain ⟨x, hx⟩ := exists_good_of_rare union le_rfl
  exact ⟨x, not_or.mp hx⟩

private theorem nonsplit_of_smaller {n l k : ℕ} {f : Coeff n 3} (hlk : l ≤ k)
    (hf : ¬ Splits l (fun x y => eval f (x + y))) :
    ¬ Splits k (fun x y => eval f (x + y)) := by
  rintro ⟨A, B, L, u, v, hA, hB, table⟩
  have hsize := Nat.pow_le_pow_right (by decide : 0 < 2) hlk
  exact hf ⟨A, B, L, u, v, hsize.trans hA, hsize.trans hB, table⟩

private theorem cubic_scale {A B r : ℕ} (ha : 0 < A) (hr : 8 * A + 8 * B ≤ r) :
    let n := 8 * r ^ 2
    let k := r ^ 2
    let l := 8 * A * r
    1 ≤ l ∧ l ≤ k ∧ A * n ≤ l ^ 2 ∧ A * 2 ≤ l ^ 3 ∧ B * n * 1 ≤ (k - l) ^ 2 := by
  intro n k l
  have hsq : r ≤ r ^ 2 := Nat.le_self_pow (by decide) _
  have hl : 1 ≤ l := Nat.mul_pos (by omega) (by omega)
  have hgap : l + 8 * B * r ≤ k := by
    unfold l k
    rw [← Nat.add_mul, sq]
    exact Nat.mul_le_mul_right r hr
  have scale (C : ℕ) : C * n ≤ (8 * C * r) ^ 2 := by
    unfold n
    rw [← Nat.mul_assoc, Nat.mul_comm C 8, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  refine ⟨hl, by omega, scale A, ?_, ?_⟩
  · have hn : 2 ≤ n := by unfold n; omega
    exact (Nat.mul_le_mul_left A hn).trans
      ((scale A).trans (Nat.pow_le_pow_right hl (by decide)))
  · rw [Nat.mul_one]
    exact (scale B).trans (Nat.pow_le_pow_left (by omega) 2)

/-- At `d = 2` and `G = 4 * r`, the lower bound has failure exponent
`⌊G²/400⌋`, which is at least two throughout this family. -/
theorem coordinate_program_lower_applied :
    ∃ R : ℕ, 8 ≤ R ∧ ∀ u : ℕ,
      let r := R + u
      2 ≤ (4 * r) ^ 2 / 400 ∧
      Rare (fun f : Coeff (8 * r ^ 2) 3 =>
        ∃ (s : ℕ) (P : Program (8 * r ^ 2) s),
          P.IsCoordinate ∧ P.run = eval f ∧ s * 2 ^ (4 * r + 2 + 6) < 2 ^ (8 * r ^ 2))
        ((4 * r) ^ 2 / 400) := by
  obtain ⟨N, bound⟩ := coordinate_program_lower 2 le_rfl
  refine ⟨8 + N, Nat.le_add_right _ _, ?_⟩
  intro u r
  have hG := Nat.pow_le_pow_left (show 32 ≤ 4 * r by unfold r; omega) 2
  have large : N ≤ 8 * r ^ 2 := by
    have : r ≤ r ^ 2 := Nat.le_self_pow (by decide) _
    have : N ≤ r := by unfold r; omega
    omega
  exact ⟨by omega, bound (8 * r ^ 2) large (4 * r) (root_bounds r).1 (root_bounds r).2⟩

private theorem hard_cubics :
    ∃ R : ℕ, 8 ≤ R ∧ ∀ r : ℕ, R ≤ r →
        let n := 8 * r ^ 2
        let k := r ^ 2
        ∃ f : Coeff n 3, ¬ Splits k (fun x y => eval f (x + y)) ∧
          SumsetSignBound k 1 (eval f) ∧
          ∀ (s : ℕ) (P : Program n s), P.IsCoordinate → P.run = eval f →
            2 ^ n ≤ s * 2 ^ (4 * r + 2 + 6) := by
  obtain ⟨N, hN, tailLower⟩ := coordinate_program_lower_applied
  obtain ⟨A, ha, tail⟩ := rectangle_tail 2 le_rfl
  obtain ⟨B, _, bias⟩ := cubic_bias
  let R := N + 8 * A + 8 * B
  refine ⟨R, by unfold R; omega, ?_⟩
  intro r hr n k
  have rare := tailLower (r - N)
  rw [Nat.add_sub_of_le (show N ≤ r by unfold R at hr; omega)] at rare
  let l := 8 * A * r
  obtain ⟨hl, hlk, hrect, hcube, hsize⟩ :=
    cubic_scale (B := B) (r := r) ha (by unfold R at hr; omega)
  have hkn : k ≤ n := by unfold k n; omega
  have splitRare := tail n l 2 hl (hlk.trans hkn) hrect hcube (fun _ _ => 0)
  obtain ⟨f, hf, hhard⟩ := avoid_both splitRare (rare_of_imp rare.2 (fun _ => id) rare.1)
  have noSplit : ¬ Splits l (fun x y => eval f (x + y)) := by
    simpa only [add_zero] using hf
  refine ⟨f, nonsplit_of_smaller hlk noSplit,
    sumset_sign_bound_of_cubic_bias bias n k l 1 hl hlk hkn le_rfl hsize f noSplit, ?_⟩
  exact fun s P coord computes => le_of_not_gt fun h => hhard ⟨s, P, coord, computes, h⟩

private theorem internal_edge {n k s : ℕ} {f : Coeff n 3} {P : Program n s}
    (hkn : k ≤ n) (hf : ¬ Splits k (fun x y => eval f (x + y)))
    (computes : P.run = eval f) : ∃ u v : Fin s, P.root = .inl u ∧ P.Edge u v := by
  by_contra noEdge
  obtain ⟨q, g, run⟩ : ∃ (q : V n →ₗ[F] F) (g : F → F), ∀ x, P.run x = g (q x) := by
    cases hr : P.root with
    | inr c =>
      refine ⟨0, fun _ => c, fun x => ?_⟩
      rw [Program.run, hr, P.runFrom_inr]
    | inl u =>
      refine ⟨P.query u, fun a => Sum.elim (fun _ => 0) id (P.branch u a), fun x => ?_⟩
      dsimp only
      rw [Program.run, hr, P.runFrom_inl]
      cases he : P.branch u (P.query u x) with
      | inl v => exact False.elim (noEdge ⟨u, v, hr, _, he⟩)
      | inr c => exact P.runFrom_inr x c
  have affine (a b : F) : g (a + b) = (g a + g 0) + g b := by
    have binary : ∀ z : F, z = 0 ∨ z = 1 := by decide
    have twice : ∀ z : F, z + z = 0 := by decide
    rcases binary a with rfl | rfl
    · rw [zero_add, twice, zero_add]
    rcases binary b with rfl | rfl
    · rw [add_zero, add_assoc, twice, add_zero]
    · rw [twice, add_right_comm, twice, zero_add]
  have size : 2 ^ k ≤ (Finset.univ : Finset (V n)).card := by
    rw [cube_size]
    exact Nat.pow_le_pow_right (by decide) hkn
  apply hf
  refine ⟨Finset.univ, Finset.univ, 0, fun x => g (q x) + g 0, fun y => g (q y),
    size, size, fun x _ y _ => ?_⟩
  simpa only [← computes, run, map_add, LinearMap.zero_apply, zero_add] using affine (q x) (q y)

/-- At `n = 8 * r ^ 2` and `G = 4 * r`, an exact coordinate program for the same
cubic meets both size bounds and has an internal edge from its root. -/
theorem coordinate_program_upper_applied :
    ∃ r : ℕ, 8 ≤ r ∧
      let n := 8 * r ^ 2
      ∃ (f : Coeff n 3) (s : ℕ) (P : Program n s) (u v : Fin s),
        P.root = .inl u ∧ P.Edge u v ∧ P.IsCoordinate ∧ P.run = eval f ∧
        ¬ Splits (r ^ 2) (fun x y => eval f (x + y)) ∧ SumsetSignBound (r ^ 2) 1 (eval f) ∧
        2 ^ n ≤ s * 2 ^ (4 * r + 2 + 6) ∧ s * 2 ^ (4 * r) ≤ 2 ^ (n + 2 + 5) := by
  obtain ⟨N, upper⟩ := coordinate_program_upper 2 le_rfl
  obtain ⟨R, hR, cubics⟩ := hard_cubics
  let r := R + N
  have large : N ≤ 8 * r ^ 2 := by
    have hsq : r ≤ r ^ 2 := Nat.le_self_pow (by decide) _
    have hNr : N ≤ r := by unfold r; omega
    omega
  obtain ⟨f, hf, sign, lower⟩ := cubics r (by unfold r; omega)
  obtain ⟨s, P, coord, computes, size⟩ :=
    upper (8 * r ^ 2) large (4 * r) (root_bounds r).1 (root_bounds r).2 f
  obtain ⟨u, v, root, edge⟩ := internal_edge (by omega) hf computes
  exact ⟨r, by unfold r; omega, f, s, P, u, v,
    root, edge, coord, computes, hf, sign, lower s P coord computes, size⟩

/-- For the exact cubic program, the two span conditions hold across a root edge
and at its reachable child. -/
theorem coordinate_is_strong_applied :
    ∃ r : ℕ, 1 ≤ r ^ 2 ∧
      let n := 8 * r ^ 2
      ∃ (f : Coeff n 3) (s : ℕ) (P : Program n s) (u v : Fin s),
        P.IsCoordinate ∧ P.IsStrong ∧ P.run = eval f ∧
        ¬ Splits (r ^ 2) (fun x y => eval f (x + y)) ∧ SumsetSignBound (r ^ 2) 1 (eval f) ∧
        P.root = .inl u ∧ P.Edge u v ∧ Disjoint (P.past u) (P.future v) ∧
        P.past v ⊓ P.future v = Submodule.span F {P.query v} := by
  obtain ⟨r, hr, f, s, P, u, v, root, edge, coord, computes, hf, sign, _⟩ :=
    coordinate_program_upper_applied
  have strong := coordinate_is_strong (8 * r ^ 2) s P coord
  have reachable : P.Reachable v := ⟨u, root, Relation.ReflTransGen.single edge⟩
  have hk : 1 ≤ r ^ 2 := Nat.pow_pos (by omega)
  exact ⟨r, hk, f, s, P, u, v, coord, strong, computes, hf, sign, root, edge,
    (by
      obtain ⟨i, hi, edges⟩ := coord
      exact (strong_of_coordinate_edges P i hi edges).1 u v edge), strong.2 v reachable⟩

/-- At entropy `r ^ 2`, exact computation of this nonsplitting cubic gives the
strict size inequality for the strong program. -/
theorem strong_program_lower_applied :
    ∃ r : ℕ, 1 ≤ r ^ 2 ∧
      let n := 8 * r ^ 2
      ∃ (f : Coeff n 3) (s : ℕ) (P : Program n s),
        P.IsStrong ∧ P.run = eval f ∧ SumsetSignBound (r ^ 2) 1 (eval f) ∧
        2 ^ n < 2 * s * 2 ^ (2 * r ^ 2) := by
  obtain ⟨r, hk, f, s, P, _, _, _, strong, computes, hf, sign, _⟩ :=
    coordinate_is_strong_applied
  exact ⟨r, hk, f, s, P, strong, computes, sign,
    strong_program_lower (8 * r ^ 2) (r ^ 2) (eval f) hk (by omega) hf s P strong computes⟩

/-- A program reading just one bit agrees with the same cubic on
at most seven eighths of the inputs. -/
theorem strong_program_agreement_applied :
    ∃ r : ℕ, 1 ≤ r ^ 2 ∧
      let n := 8 * r ^ 2
      ∃ (f : Coeff n 3) (P : Program n 1),
        SumsetSignBound (r ^ 2) 1 (eval f) ∧ P.IsStrong ∧
        (Nat.card {x : V n // P.run x = eval f x} : ℝ) / 2 ^ n ≤ 7 / 8 := by
  obtain ⟨r, hk, f, _, _, _, _, sign, _⟩ := strong_program_lower_applied
  let n := 8 * r ^ 2
  let i : Fin n := ⟨0, by unfold n; omega⟩
  let P : Program n 1 :=
    { root := .inl 0
      query := fun _ => LinearMap.proj i
      branch := fun _ b => .inr b
      forward := fun _ _ _ h => by cases h }
  have strong : P.IsStrong := by
    apply coordinate_is_strong n 1
    refine ⟨fun _ => i, fun _ => rfl, ?_⟩
    rintro u v ⟨a, ha⟩
    cases ha
  have agree := strong_program_agreement n (r ^ 2) 1 (eval f) hk (by unfold n; omega)
    le_rfl sign 1 P strong
  refine ⟨r, hk, f, P, sign, strong, agree.trans ?_⟩
  have room : 2 ^ (2 * r ^ 2 + 3) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) (by unfold n; omega)
  rw [pow_add] at room
  have small : (2 : ℝ) ^ (2 * r ^ 2) / 2 ^ n ≤ 1 / 8 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [room])
  rw [Nat.cast_one, one_mul]
  linarith only [small]

end PolynomialSums.Examples
