module

public import ConductorDescent.SmallNorm.SeptChoice
import ConductorDescent.Interval.PowerImages

/-!
# The edges of an exterior class

The seven translates of a class outside the twenty-first
roots use disjoint unordered edges. Their union misses at
least one edge. Otherwise the three neighbours of a fixed
vertex would have pairwise distinct twenty-first powers
but only two possible values.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary Finset ConductorDescent.Interval

variable {k m : ℕ} {H : ℕ → ℂ} {q : ℂ} {l : Fin 7 → ℕ}

/-- One of the seven translates of an exterior class. -/
@[expose]
noncomputable def translate (q : ℂ) (i : Fin 7) := root 7 ^ i.val * q

theorem translate_mem (hq : q ∈ roots k) (seven : 7 ∣ k) (i : Fin 7) :
    translate q i ∈ roots k := by
  change (root 7 ^ i.val * q) ^ k = 1
  rw [mul_pow, letter_of_dvd seven (letter_pow primitive.pow_eq_one), one_mul]
  exact hq

private theorem power (q : ℂ) (i : Fin 7) : ((translate q i) ^ 3) ^ 7 = q ^ 21 := by
  have h : (root 7 ^ i.val) ^ (3 * 7) = 1 :=
    letter_of_dvd (by decide : 7 ∣ 3 * 7) (letter_pow primitive.pow_eq_one)
  rw [translate, ← pow_mul, mul_pow, h, one_mul]

theorem translates_outside (far : q ^ 21 ≠ 1) (i : Fin 7) : (translate q i) ^ 3 ≠ 1 := by
  intro eq
  exact far (by rw [← power q i, eq, one_pow])

theorem disjoint_translates (bs : Bases k m H) (hq : q ∈ roots k) (far : q ^ 21 ≠ 1)
    (ls : ∀ i, Route m H (translate q i) (l i)) :
    ∀ i j : Fin 7, i ≠ j → Disjoint (support (l i)) (support (l j)) := by
  intro i j ne
  apply disjoint_edges bs (ls i) (ls j)
  · intro same
    rw [translate, translate, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at same
    have eq := exponents (mul_right_cancel₀
      (pow_ne_zero 3 (letter_ne_zero bs.odd.pos.ne' hq)) same)
    exact ne (Fin.ext (by omega))
  intro eq
  have unit := congrArg (· ^ 7) eq
  rw [mul_pow, power, power, one_pow, ← sq] at unit
  exact far (coprime_roots bs.odd.coprime_two_left unit (letter_pow hq))

private theorem projection {i : Fin 7} {a b : ℕ}
    (h : Connects H (translate q i ^ 3) a b) :
    H a ^ 21 = q ^ 21 * H b ^ 21 ∨ H b ^ 21 = q ^ 21 * H a ^ 21 := by
  have eq (x y : ℕ) (e : H x ^ 3 = translate q i ^ 3 * H y ^ 3) :
      H x ^ 21 = q ^ 21 * H y ^ 21 := by
    have v := congrArg (· ^ 7) e
    rw [mul_pow, power, ← pow_mul, ← pow_mul] at v
    exact v
  exact h.imp (eq _ _) (eq _ _)

private theorem collide {u v x y z : ℂ} (nz : u ≠ 0)
    (a : x = u * v ∨ v = u * x) (b : y = u * v ∨ v = u * y)
    (c : z = u * v ∨ v = u * z) : x = y ∨ x = z ∨ y = z := by
  have alt {r : ℂ} (h : r = u * v ∨ v = u * r) : r = u * v ∨ r = v / u :=
    h.imp_right fun eq => (eq_div_iff nz).mpr ((mul_comm r u).trans eq.symm)
  exact by
    rcases alt a with a | a <;> rcases alt b with b | b <;> rcases alt c with c | c <;> grind

theorem missing_outer (bs : Bases k m H) (hq : q ∈ roots k) (far : q ^ 21 ≠ 1)
    (ls : ∀ i, Route m H (translate q i) (l i)) :
    (univ.biUnion fun i => support (l i)) ≠ univ := by
  intro all
  have step (a b : ℕ) (ha : a < 4) (hb : b < a) :
      (H a ^ 21 = q ^ 21 * H b ^ 21 ∨ H b ^ 21 = q ^ 21 * H a ^ 21) ∧
      H a ^ 21 ≠ H b ^ 21 := by
    obtain ⟨r, x, y⟩ := edge_of_lt ha hb
    have mem : r ∈ univ.biUnion fun i => support (l i) := by rw [all]; exact mem_univ _
    obtain ⟨i, _, hr⟩ := mem_biUnion.mp mem
    obtain ⟨_, low, adj⟩ := (ls i).connection hr
    rw [x, y] at adj
    rw [y] at low
    have eq := projection adj
    refine ⟨eq, fun same => far (mul_right_cancel₀ (pow_ne_zero 21 (bs.ne low)) ?_)⟩
    rw [same] at eq
    exact eq.elim (fun z => z.symm.trans (one_mul _).symm)
      (fun z => z.symm.trans (one_mul _).symm)
  have h := collide (pow_ne_zero 21 (letter_ne_zero bs.odd.pos.ne' hq))
    (step 1 0 (by decide) (by decide)).1 (step 2 0 (by decide) (by decide)).1
    (step 3 0 (by decide) (by decide)).1
  rcases h with eq | eq | eq
  · exact (step 2 1 (by decide) (by decide)).2 eq.symm
  · exact (step 3 1 (by decide) (by decide)).2 eq.symm
  exact (step 3 2 (by decide) (by decide)).2 eq.symm

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
