module

public import ConductorDescent.SmallNorm.CodeBlocks
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.PowerImages

/-!
# Limits on the lengths of marked cycles

The three lists of marks all contain three different cube labels.
A block of eleven or more terms could meet the base in at most
one letter. In a list of length at most fifteen, the remaining
places could hold at most one triangle.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary Finset

variable {k d : ℕ} {ξ : ℂ} {X Y : Multiset ℂ} {D : Fin d → ℕ}

/-- The complementary set of seventh roots. -/
@[expose]
def rest : Fin 4 → ℕ := ![30, 60, 75, 90]

/-- Three pairwise distinct labels after cubing. -/
@[expose]
def DistinctCubes (D : Fin d → ℕ) : Prop :=
  ∃ i j l, (D i * 3) % 105 ≠ (D j * 3) % 105 ∧
    (D i * 3) % 105 ≠ (D l * 3) % 105 ∧ (D j * 3) % 105 ≠ (D l * 3) % 105

private theorem short_cubes (split : LengthCycles k (fun q => q = 3 ∨ q = 5 ∨ q = 7) Y)
    (len : Y.card ≤ 4) (a b : ℂ) (ha : a ∈ Y) (hb : b ∈ Y) : a ^ 3 = b ^ 3 := by
  rcases split.at_most_one (p := 3) (fun _ _ _ h => by omega) (by omega) with
    empty | ⟨q, c, qp, _, _, good, eq⟩
  · simp [empty] at ha
  rw [eq, card_cycleBag] at len
  obtain rfl : q = 3 := by omega
  rw [eq] at ha hb
  exact (cycle_power qp ha).trans (cycle_power qp hb).symm

private theorem restricted (ho : Odd k) (h : IsPrimitiveRoot ξ 105)
    (split : Cycles k X) (len : X.card ≤ 15) (sub : marks ξ D ≤ X)
    (three : DistinctCubes D) :
    LengthCycles k (fun q => q = 3 ∨ q = 5 ∨ q = 7) X := by
  obtain ⟨Y, Z, eq, ys, zs⟩ := separate_cycles split (fun q => q = 3 ∨ q = 5 ∨ q = 7)
  have high (p : ℕ) (pp : p.Prime) (pd : p ∣ k) (miss : ¬(p = 3 ∨ p = 5 ∨ p = 7)) :
      11 ≤ p := by
    by_contra! low
    have small : ∀ p : Fin 11, p.val.Prime → 3 ≤ p.val →
        p.val = 3 ∨ p.val = 5 ∨ p.val = 7 := by decide
    exact miss (small ⟨p, low⟩ pp (odd_ge_three pp (ho.of_dvd_nat pd)))
  rw [eq, Multiset.card_add] at len
  rcases zs.at_most_one high (by omega) with nil | ⟨p, a, pp, pd, _, out, part⟩
  · rwa [eq, nil, add_zero]
  rw [part, card_cycleBag] at len
  have long := high p pp pd out
  have cop : p.Coprime 105 := by
    have test : ∀ j : Fin 16, 11 ≤ j.val → j.val.Prime → j.val.Coprime 105 := by decide
    exact test ⟨p, by omega⟩ long pp
  have hit (i) : ξ ^ D i ∈ Y ∨ ξ ^ D i ∈ cycleBag p a := by
    rw [← Multiset.mem_add, ← part, ← eq]
    exact Multiset.mem_of_le sub (Multiset.mem_map_of_mem _ (mem_univ_val i))
  let c := fun i => (ξ ^ D i) ^ 3
  have left (i j) (hi : ξ ^ D i ∈ Y) (hj : ξ ^ D j ∈ Y) : c i = c j :=
    short_cubes ys (by omega) _ _ hi hj
  have right (i j) (hi : ξ ^ D i ∈ cycleBag p a) (hj : ξ ^ D j ∈ cycleBag p a) : c i = c j :=
    congrArg (· ^ 3) (Interval.equal_powers cop pp.pos
      ((cycle_power pp hi).trans (cycle_power pp hj).symm)
      ((show (ξ ^ D i) ^ 105 = 1 from letter_pow h.pow_eq_one).trans
        (show (ξ ^ D j) ^ 105 = 1 from letter_pow h.pow_eq_one).symm))
  have same (i j) (e : c i = c j) : D i * 3 % 105 = D j * 3 % 105 := by
    apply h.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    rw [mod_power h, mod_power h, pow_mul, pow_mul]
    exact e
  obtain ⟨i, j, l, ij, il, jl⟩ := three
  exfalso
  rcases hit i with u | u <;> rcases hit j with v | v <;> rcases hit l with w | w
  all_goals first
    | exact ij (same i j (left i j u v))
    | exact ij (same i j (right i j u v))
    | exact il (same i l (left i l u w))
    | exact il (same i l (right i l u w))
    | exact jl (same j l (left j l v w))
    | exact jl (same j l (right j l v w))

private theorem few_labels (split : LengthCycles k (fun q => q = 3 ∨ q = 5 ∨ q = 7) X) :
    3 * (powerImage 105 X).card ≤ X.card := by
  induction split with
  | nil => simp [powerImage]
  | @cons p a pp _ _ ok Y _ ih =>
    have dv : p ∣ 105 := by rcases ok with rfl | rfl | rfl <;> decide
    have := (labels_add 105 (cycleBag p a) Y).trans (Nat.add_le_add_right
      (labels_cycle pp dv a) _)
    rw [Multiset.card_add, card_cycleBag]
    omega

theorem marked_blocks (ho : Odd k) (h : IsPrimitiveRoot ξ 105)
    (split : Cycles k (X + marks ξ D)) (len : X.card + d ≤ 15)
    (small : ∀ i, D i < 105) (three : DistinctCubes D) :
    Blocks (codes ξ X + bag D) ∧ (powerImage 105 X).card ≤ 5 := by
  have total : (X + marks ξ D).card ≤ 15 := by rwa [Multiset.card_add, marks, card_rowBag,
    Fintype.card_fin]
  have bound := restricted ho h split total le_add_self three
  have count := (few_labels bound).trans total
  have sub := card_le_card (labels_mono 105 (le_self_add : X ≤ X + marks ξ D))
  exact ⟨by simpa only [codes_add, codes_marks h small] using code_blocks h ho.pos bound,
    by omega⟩

end ConductorDescent.SmallNorm.Time
