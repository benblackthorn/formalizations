module

public import ConductorDescent.SmallNorm.WaveBounds
import ConductorDescent.Boundary.Conjugation
import ConductorDescent.SmallNorm.CycleLengths
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Interval.TriangleLists

/-!
# Four active inverse pairs

The eight coefficients split into a triangle and a pentagon.
Inversion fixes the phase of the pentagon, and the total product
then fixes the triangle. Three inverse pairs are fifth roots and
the remaining pair consists of the two nontrivial third roots.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary ConductorDescent.Interval

variable {k : ℕ} {x y z w : ℂ} {X : Multiset ℂ}

private noncomputable def twin (x : ℂ) : Multiset ℂ := x ::ₘ {star x}

private theorem twin_legal (hx : x ∈ roots k) : AllLetters k (twin x) := by
  intro z hz
  simp only [twin, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  exact star_letter hx

private theorem twin_count (x c : ℂ) :
    powerCount 5 (star c) (twin x) = powerCount 5 c (twin x) := by
  have rev : (star c = x ^ 5) ↔ c = star (x ^ 5) := by
    rw [← star_inj (x := star c) (y := x ^ 5), star_star]
  simp only [powerCount, twin, Multiset.map_cons, Multiset.map_singleton,
    Multiset.count_cons, Multiset.count_singleton, ← star_pow, star_inj, ← rev]
  rw [add_comm]

private theorem star_eq_one {u : ℂ} : star u = 1 ↔ u = 1 := by
  rw [← star_inj (x := star u) (y := 1), star_one, star_star]

private theorem count_identity (x : ℂ) :
    powerCount 5 1 (twin x) = if x ^ 5 = 1 then 2 else 0 := by
  have equiv : 1 = (star x) ^ 5 ↔ x ^ 5 = 1 := by
    rw [← star_pow, eq_comm, star_eq_one]
  simp only [powerCount, twin, Multiset.map_cons, Multiset.map_singleton,
    Multiset.count_cons, Multiset.count_singleton, equiv, eq_comm (a := (1 : ℂ)) (b := x ^ 5)]
  split <;> decide

private theorem eight (ho : Odd k) (least : 3 = k.minFac)
    (legal : AllLetters k X) (zero : X.sum = 0) (size : X.card = 8) (prod : X.prod = 1)
    (symm : ∀ c, powerCount 5 (star c) X = powerCount 5 c X) :
    powerCount 5 1 X = 6 ∧
      (∀ u ∈ X, u ^ 5 ≠ 1 → u ^ 3 = 1) ∧
      (∀ u, X.count u ≤ 2 ∧ (2 ≤ X.count u → u = 1)) := by
  obtain ⟨p, q, pp, qp, low, le, sum, _, _, a, ha, b, hb, eq⟩ :=
    sorted_two ho least (short_zero_cycles ho least X legal (by omega) zero)
      (by omega) (by rw [size]; decide) (by omega)
  have four : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pp
  obtain rfl : p = 3 := by omega
  obtain rfl : q = 5 := by omega
  have base : b ^ 5 = 1 := by
    by_contra miss
    have diff : b ^ 5 ≠ star (b ^ 5) := by
      intro h
      apply miss
      exact coprime_roots ho.coprime_two_left
        (by rw [sq]; exact (congrArg (b ^ 5 * ·) h).trans (mul_star ho (letter_pow hb)))
        (letter_pow hb)
    have h := symm (b ^ 5)
    rw [eq, powerCount_add, powerCount_add, count_full qp dvd_rfl,
      count_full qp dvd_rfl, ite_eq_left rfl, ite_eq_right diff] at h
    have bound := powerCount_other ho.pos.ne' qp pp (by decide) (star (b ^ 5)) ha
    omega
  rw [eq, Multiset.prod_add, odd_cycle_product (by decide), odd_cycle_product (by decide),
    base, mul_one] at prod
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [powerCount_add, count_full qp dvd_rfl, count_coprime ho.pos ha pp (by decide),
      base, one_pow, pow_right_comm a, prod, one_pow]
    simp
  · intro u hu ne
    rcases Multiset.mem_add.mp hu with h | h
    · exact (cycle_power pp h).trans prod
    exact (ne ((cycle_power qp h).trans base)).elim
  intro u
  rw [Multiset.count_add, Triangles.cycle_multiplicity pp (letter_ne_zero ho.pos.ne' ha),
    Triangles.cycle_multiplicity qp (letter_ne_zero ho.pos.ne' hb), base, prod]
  split_ifs <;> try omega
  exact ⟨by decide, fun _ => coprime_roots (by decide : Nat.Coprime 3 5) (by assumption)
    (by assumption)⟩

private theorem distinct (count : ∀ u, X.count u ≤ 2 ∧ (2 ≤ X.count u → u = 1))
    (le : twin x + twin y ≤ X) : x ≠ y := by
  rintro rfl
  have h := Multiset.count_le_of_le x le
  simp only [Multiset.count_add, twin, Multiset.count_cons_self] at h
  have one := (count x).2 (by omega)
  subst x
  simp only [star_one, Multiset.count_singleton_self] at h
  have := (count 1).1
  omega

theorem no_eight (ho : Odd k) (least : 3 = k.minFac)
    (hx : x ∈ roots k) (hy : y ∈ roots k) (hz : z ∈ roots k) (hw : w ∈ roots k)
    (zero : x + star x + (y + star y) + (z + star z + (w + star w)) = 0)
    (first : Tests k x y z w) (second : Tests k z w (star x) (star y)) : False := by
  let S := twin x + twin y + (twin z + twin w)
  have legal : AllLetters k S := by
    intro u hu
    simp only [S, Multiset.mem_add] at hu
    exact hu.elim (fun e => e.elim (twin_legal hx u) (twin_legal hy u))
      (fun e => e.elim (twin_legal hz u) (twin_legal hw u))
  have prod : S.prod = 1 := by
    simp only [S, twin, Multiset.prod_add, Multiset.prod_cons, Multiset.prod_singleton,
      mul_star ho hx, mul_star ho hy, mul_star ho hz, mul_star ho hw, mul_one]
  obtain ⟨six, tri, count⟩ := eight ho least legal (by
    simpa only [S, twin, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton] using zero)
    (by simp [S, twin]) prod (by intro c; simp only [S, powerCount_add, twin_count])
  have xy := distinct count (x := x) (y := y) le_self_add
  have zw := distinct count (x := z) (y := w) le_add_self
  have dv : 3 ∣ k := by rw [least]; exact Nat.minFac_dvd k
  have tx : x ^ 5 ≠ 1 → x ^ 3 = 1 := tri _ (by simp [S, twin])
  have ty : y ^ 5 ≠ 1 → y ^ 3 = 1 := tri _ (by simp [S, twin])
  have tz : z ^ 5 ≠ 1 → z ^ 3 = 1 := tri _ (by simp [S, twin])
  have tw : w ^ 5 ≠ 1 → w ^ 3 = 1 := tri _ (by simp [S, twin])
  simp only [S, powerCount_add, count_identity] at six
  have not_one (v : ℂ) (bad : v ^ 5 ≠ 1) : v ≠ 1 := by rintro rfl; simp at bad
  by_cases both : x ^ 5 = 1 ∧ y ^ 5 = 1
  · apply first.no_four ho dv hx hy both.1 both.2 xy
    rw [ite_eq_left both.1, ite_eq_left both.2] at six
    split_ifs at six <;> first | omega | grind
  have other : z ^ 5 = 1 ∧ w ^ 5 = 1 := by split_ifs at six <;> first | omega | grind
  apply second.no_four ho dv hz hw other.1 other.2 zw
  simp only [Ne, ← star_pow, star_eq_one]
  rw [ite_eq_left other.1, ite_eq_left other.2] at six
  split_ifs at six <;> first | omega | grind

end ConductorDescent.SmallNorm.Time.Ten.Wave
