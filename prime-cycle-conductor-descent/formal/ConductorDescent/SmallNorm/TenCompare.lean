module

public import ConductorDescent.SmallNorm.TenScores
import ConductorDescent.SmallNorm.LeftPartitions
import ConductorDescent.SmallNorm.RightPartitions
import ConductorDescent.Interval.Realization

/-!
# Comparing the crossing class and its lag table

The crossing equation puts both rows in one class. The two lag
equations then identify a residue required by the first row and
excluded by the second. For an exterior block use the partition
obtained after recovering the relative exponents.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {s : G → Bool} {k d : ℕ} {f : Bool}
  {ξ z : ℂ} {U V : Word} {A B : G → ℂ} {r v : Fin 126} {t u : Fin 10 ≃ G}
  {D : Fin d → ℕ}

private theorem forced (a b c : ℕ)
    (eq : (a : ZMod modulus) + b + c * (weight 0 : ZMod modulus) = 0) :
    a % modulus = opposite c b := by
  have van : ((↑(a + (b + c * weight 0)) : ZMod modulus)) = 0 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ← add_assoc, eq]
  have zero := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp van)
  unfold opposite
  unfold modulus at zero ⊢
  omega

private theorem at_one (h : IsPrimitiveRoot ξ 105) :
    residue (n := modulus) ξ weight 1 = weight 0 := by
  rw [← pow_zero ξ, residue_at h weight (by decide)]

private theorem clash (first : LeftTest U r) (second : RightTest V v)
    (cross : crossingScore U r % modulus = opposite 10 (crossingScore V v))
    (p q i j : Fin 24) (small : p.val < 6)
    (scores : cost U r p q % modulus = opposite (2 * (1 + multiplier)) (cost V v i j)) : False := by
  unfold LeftTest at first
  rw [cross] at first
  let a := classes.get (opposite 10 (crossingScore V v))
  have pos : a ≠ 0 := first.1
  have lim : a ≤ 12 := second.1
  let c : Fin 12 := ⟨a - 1, by omega⟩
  have eq : a = c.val + 1 := by dsimp only [c]; omega
  have left : present c (cost U r p q % modulus) = true :=
    first.2 c eq ⟨p.val, small⟩ q
  rw [scores, second.2 c eq i j] at left
  exact Bool.false_ne_true left

private theorem compare (h : Data k A B s) (root : IsPrimitiveRoot ξ 105)
    (left : Matches ξ A s U r t) (right : Matches ξ B s V v u)
    (first : First U) (second : Second f V) (ok : Admitted f V v) : False := by
  have test := residue_test root weighted
  have cross := h.cross test
  rw [left.cross, right.cross, at_one root, nsmul_eq_mul] at cross
  obtain ⟨g, inside, ne, step⟩ := left.1.start h.sides
  have ne₂ : g ^ 2 ≠ 1 := by
    intro e
    have dv := orderOf_dvd_of_pow_eq_one e
    rw [h.sides.order inside ne] at dv
    contradiction
  obtain ⟨p, q, low, ascore⟩ := left.lags h.sides inside ne
  obtain ⟨i, j, _, bscore⟩ := right.lags h.sides inside ne
  apply clash (left_test first r) (right_test second ok) (forced _ _ _ ?_) p q i j
    (low step) (forced _ _ _ ?_)
  · push_cast
    linear_combination cross
  have one := h.lag test g ne
  have two := h.lag test (g ^ 2) ne₂
  rw [at_one root] at one two
  rw [← ascore, ← bscore]
  push_cast
  linear_combination one + (multiplier : ZMod modulus) * two

private theorem read_plain (root : IsPrimitiveRoot ξ 105) (ext : Eight.External z) (i : ℕ) :
    Reads ξ (min i 105) (Eight.read ξ z i) := by
  by_cases lo : i < 105
  · rw [min_eq_left lo.le, Reads, ite_eq_left lo, Eight.read_base _ _ lo]
  rw [min_eq_right (not_lt.mp lo), Reads, ite_eq_right (by decide), Eight.read,
    ite_eq_right (by omega : i / 105 ≠ 0), mul_pow, pow_right_comm ξ,
    root.pow_eq_one, one_pow, mul_one]
  exact ext.2

theorem Data.exclude (h : Data k A B s) (mark : Completion k B ξ D) (check : Checks D f)
    (first : First U) (left : Fits ξ U (rowBag A))
    (second : Second f V) (hz : Eight.External z)
    (eq : rowBag B = rowBag (fun i => Eight.read ξ z (V i))) : False := by
  obtain ⟨r, t, a⟩ := left.matches mark.root first.bound h.sides.halves
  obtain ⟨u, read⟩ := Interval.match_bags eq.symm
  obtain ⟨v, aligned⟩ := align h.sides.halves u
  have bound := second.bounds.1
  have b : Matches ξ B s V v u := by
    refine ⟨aligned, fun i j => ?_⟩
    rw [read, read]
    simpa only [one_mul] using
      edge_value mark.root hz (a := 1) (by simp) (bound i) (bound j)
  exact compare h mark.root a b first second (h.admitted mark check aligned bound
    (fun i => by rw [read]; exact read_plain mark.root hz _))

end ConductorDescent.SmallNorm.Time.Ten
