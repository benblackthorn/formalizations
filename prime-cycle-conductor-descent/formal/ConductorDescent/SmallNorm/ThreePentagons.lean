module

public import ConductorDescent.SmallNorm.SymmetricProfile
import ConductorDescent.SmallNorm.DirectedProfile
import ConductorDescent.Interval.PowerImages

/-!
# Three full pentagons under the rectangle law at nineteen

If one pentagon has a fifth power different from the other two,
choose two test letters on that pentagon or its translate to the
fifth roots. The marked seventh roots do not contribute, so the
three-column test applies.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [CommGroup G] [Fintype G] {B : G → ℂ}
  {k : ℕ} {a b c w v : ℂ} {D : Multiset ℂ}

theorem base_probe (c : ℂ) :
    ∃ w, Probe w w⁻¹ ∧ w ∈ roots 5 ∧ Avoids 7 c w := by
  have hk : 0 < (1 : ℕ) := by decide
  have one : (1 : ℂ) ∈ roots 1 := one_pow _
  obtain ⟨w, hw, _, _, _, left, _⟩ := pentagon_sites hk one (by decide : Nat.Coprime 5 7) c
  obtain ⟨v, hv, ne, _, pair⟩ := seventh_partner hk one (one_pow _) (dvd_refl _) hw left
  have nw := pentagon_nonzero one_ne_zero hw
  have e : w * v = 1 := by
    apply equal_powers (by decide : Nat.Coprime 5 7) (by decide)
    · rw [mul_pow, cycle_power (by decide) hw, cycle_power (by decide) hv, one_pow, one_mul]
    exact (show (w * v) ^ 7 = 1 from pair).trans (one_pow _).symm
  have inv : v = w⁻¹ := (mul_eq_one_iff_eq_inv₀ nw).mp ((mul_comm _ _).trans e)
  subst v
  have fw : w ^ 5 = 1 := (cycle_power (by decide) hw).trans (one_pow _)
  exact ⟨w, ⟨nw, inv_ne_zero nw, ne, by rw [inv_pow, fw, inv_one], left.1,
    by rw [inv_pow]; exact inv_ne_one.mpr left.1⟩, fw, left⟩

omit [Fintype G] in
private theorem quiet (legal : AllLetters 7 D) (test : Probe w v)
    {L : Multiset G} (letters : L.map B = D) (d : ℂ) (hd : d ∈ roots 7) :
    profile B D L w v d = 1 := by
  apply profile_miss legal test.left test.right hd
  rw [letters]
  intro x hx
  rw [show x ^ 7 = 1 from legal _ hx]
  exact ⟨test.first.symm, test.second.symm, test.reverse.first.symm, test.reverse.second.symm⟩

private theorem repeated (size : Fintype.card G = 19) (ho : Odd k)
    (law : RectangleLaw (moment B D)) (F : SevenFrame D true)
    (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
    (eq : rowBag B = D + (cycleBag 5 a + (cycleBag 5 b + cycleBag 5 c))) :
    a ^ 5 = b ^ 5 ∨ a ^ 5 = c ^ 5 := by
  by_contra! miss
  obtain ⟨L, X, Y, Z, form, l, hX, hY, hZ⟩ := four_blocks eq
  have na := letter_ne_zero ho.pos.ne' ha
  have x : TestedBlock a (X.map B) := by rw [hX]; exact tested_full na
  have y : TestedBlock b (Y.map B) := by rw [hY]; exact tested_full (letter_ne_zero ho.pos.ne' hb)
  have z : TestedBlock c (Z.map B) := by rw [hZ]; exact tested_full (letter_ne_zero ho.pos.ne' hc)
  by_cases base : a ^ 35 = 1
  · obtain ⟨w, test, hw, _⟩ := base_probe 1
    have root : w ^ 35 = 1 := letter_of_dvd (by decide) hw
    exact symmetric_test size law test F form (quiet F.legal test l) x y z
      (base.trans root.symm) miss.1 miss.2
  obtain ⟨w, hw, v, hv, ne, left, right⟩ :=
    pentagon_sites ho.pos ha (by decide : Nat.Coprime 5 7) 1
  have fp : Nat.Prime 5 := by decide
  have test : Probe w v :=
    ⟨pentagon_nonzero na hw, pentagon_nonzero na hv, ne,
      (cycle_power fp hw).trans (cycle_power fp hv).symm, left.1, right.1⟩
  have same : a ^ 35 = w ^ 35 := by
    change a ^ (5 * 7) = w ^ (5 * 7)
    rw [pow_mul, pow_mul, cycle_power fp hw]
  apply directed_test size law test F form (quiet F.legal test l) x y z same _ miss.1 miss.2
  rw [inv_pow, ← test.power, ← same]
  intro h
  have sq : (a ^ 35) ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (a ^ 35 * ·) h).trans (mul_inv_cancel₀ (pow_ne_zero _ na))
  exact base (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.coprime_two_left.mpr ho) (orderOf_dvd_of_pow_eq_one sq)
    (orderOf_dvd_of_pow_eq_one (show (a ^ 35) ^ k = 1 from letter_pow ha))))

theorem three_equal (size : Fintype.card G = 19) (ho : Odd k)
    (law : RectangleLaw (moment B D)) (F : SevenFrame D true)
    (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
    (eq : rowBag B = D + (cycleBag 5 a + (cycleBag 5 b + cycleBag 5 c))) :
    a ^ 5 = b ^ 5 ∧ a ^ 5 = c ^ 5 := by
  have first := repeated size ho law F ha hb hc eq
  have second := repeated size ho law F hb ha hc (by rw [eq, add_left_comm (cycleBag 5 a)])
  have third := repeated size ho law F hc ha hb (by rw [eq]; ac_rfl)
  rcases first with h | h
  · exact ⟨h, third.elim Eq.symm (fun e => h.trans e.symm)⟩
  exact ⟨second.elim Eq.symm (fun e => h.trans e.symm), h⟩

end ConductorDescent.SmallNorm
