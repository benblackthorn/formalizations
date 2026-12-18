module

public import ConductorDescent.SmallNorm.FibreBases
public import ConductorDescent.SmallNorm.FibreRank
import ConductorDescent.Interval.PowerImages

/-!
# Products from distinct cosets

For a fixed ratio modulo the third roots, a source coset has at
most one target. If the ratio is nontrivial, no reverse edge can
occur and not all four sources can occur. In the latter case
multiplying the four ratios would give a fourth root of unity
of odd order.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary Finset ConductorDescent.Interval

variable {k m : ℕ} {H : ℕ → ℂ} {q : ℂ}

private theorem cube {x y : ℂ} {i : ℕ} (eq : x * root 3 ^ i = q * y) :
    x ^ 3 = q ^ 3 * y ^ 3 := by
  have e := congrArg (· ^ 3) eq
  rw [mul_pow, period_cube, mul_one, mul_pow] at e
  exact e

private theorem pick (b : Bases k m H) (nz : q ≠ 0) (i : ℕ) :
    ∃ v : ℕ, v < 13 ∧
      (v < 12 → i < m ∧ v / 3 < m ∧ H i ^ 3 = q ^ 3 * H (v / 3) ^ 3) ∧
      ∀ j a, j < m → a < 3 → i < m →
        (v = 3 * j + a ↔ H i * root 3 ^ a = q * H j) := by
  by_cases hit : ∃ j a : ℕ, j < m ∧ a < 3 ∧ i < m ∧ H i * root 3 ^ a = q * H j
  · obtain ⟨j, a, hj, ha, hi, eq⟩ := hit
    have low := b.bound
    refine ⟨3 * j + a, by omega, fun _ => ⟨hi, by omega, ?_⟩, ?_⟩
    · rw [show (3 * j + a) / 3 = j by omega]
      exact cube eq
    intro u c hu hc _
    constructor
    · intro h
      rw [show c = a by omega, show u = j by omega, eq]
    intro e
    have ju := b.separate _ _ hj hu (mul_left_cancel₀ (pow_ne_zero 3 nz)
      ((cube eq).symm.trans (cube e)))
    subst u
    have ac := prim.pow_inj ha hc (mul_left_cancel₀ (b.ne hi) (eq.trans e.symm))
    rw [ac]
  have low := b.bound
  refine ⟨12, by decide, fun h => by omega, fun j a hj ha hi => ?_⟩
  exact iff_of_false (by omega) (fun e => hit ⟨j, a, hj, ha, hi, e⟩)

private theorem not_full (b : Bases k m H) {v : Fin 4 → ℕ}
    (used : ∀ i, v i < 12 → i.val < m ∧ v i / 3 < m ∧
      H i.val ^ 3 = q ^ 3 * H (v i / 3) ^ 3)
    (inject : ∀ i j, v i < 12 → v j < 12 → i ≠ j → v i / 3 ≠ v j / 3)
    (order : (q ^ 3) ^ 4 ≠ 1) : ¬∀ i, v i < 12 := by
  intro all
  let p (i : Fin 4) : Fin 4 := ⟨v i / 3, ((used i (all i)).2.1.trans_le b.bound)⟩
  have inj : Function.Injective p := fun i j eq =>
    by_contra fun ne => inject i j (all i) (all j) ne (congrArg Fin.val eq)
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨inj, rfl⟩)
  let f (i : Fin 4) := H i.val ^ 3
  have nz : ∏ i, f i ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 3 (b.ne (used i (all i)).1)
  have eq : (∏ i, f i) = ∏ i, q ^ 3 * f (e i) := prod_congr rfl fun i _ =>
    (used i (all i)).2.2
  rw [prod_mul_distrib, Equiv.prod_comp e f, prod_const, card_univ, Fintype.card_fin] at eq
  exact order (mul_right_cancel₀ nz (eq.symm.trans (one_mul _).symm))

theorem selection (b : Bases k m H) (rootQ : q ∈ roots k) (other : q ^ 3 ≠ 1) :
    ∃ l : ℕ, l < 13 ^ 4 ∧ Allowed m l ∧ Selection m H q l := by
  have nz := letter_ne_zero b.odd.pos.ne' rootQ
  have order : (q ^ 3) ^ 4 ≠ 1 :=
    fun e => other (coprime_roots (b.odd.coprime_two_left.pow_left 2) e (letter_pow rootQ))
  choose v props using fun i : Fin 4 => pick b nz i.val
  let l := number 13 v
  have get (i : Fin 4) : slot l i.val = v i := read_number (fun j => (props j).1) i
  have used := fun i => (props i).2.1
  have inject (i j : Fin 4) (hi : v i < 12) (hj : v j < 12) (ne : i ≠ j) :
      v i / 3 ≠ v j / 3 := by
    intro eq
    apply ne
    apply Fin.ext
    apply b.separate _ _ (used i hi).1 (used j hj).1
    rw [(used i hi).2.2, (used j hj).2.2, eq]
  refine ⟨l, number_lt fun i => (props i).1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [get]
    intro hi
    obtain ⟨u, t, eq⟩ := used i hi
    refine ⟨u, t, fun e => other ?_⟩
    rw [e] at eq
    exact mul_right_cancel₀ (pow_ne_zero 3 (b.ne u)) (eq.symm.trans (one_mul _).symm)
  · intro i j
    rw [get, get]
    intro hi hj ne
    refine ⟨inject i j hi hj ne, ?_⟩
    by_contra! bad
    have eq := (used i hi).2.2
    rw [bad.1, (used j hj).2.2, bad.2, ← mul_assoc, ← sq] at eq
    have two : (q ^ 3) ^ 2 = 1 :=
      mul_right_cancel₀ (pow_ne_zero 3 (b.ne (used i hi).1)) (eq.symm.trans (one_mul _).symm)
    exact order (by rw [show 4 = 2 * 2 from rfl, pow_mul, two, one_pow])
  · have missed := not_full b used inject order
    push Not at missed
    obtain ⟨i, hi⟩ := missed
    exact ⟨i, (get i).trans (by have := (props i).1; omega)⟩
  intro i j a hi hj ha
  let z : Fin 4 := ⟨i, hi.trans_le b.bound⟩
  rw [show slot l i = v z from get z]
  exact (props z).2.2 _ _ hj ha hi

end ConductorDescent.SmallNorm.Time.Ten.Fibre
