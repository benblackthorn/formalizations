module

public import ConductorDescent.Interval.TriangleLists
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.Parameters

/-!
# A missing singleton among the slices

If at most eight odd-order letters sum to a missing letter, add its
two companions on a triangle. They cannot occur on a three-cycle of
the resulting vanishing list or on the same longer cycle. Two disjoint
pentagons are the only remaining possibility. In particular the
original eight letters are all distinct.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

variable {k : ℕ} {X : Multiset ℂ}

/-- Separate one cycle containing a specified occurrence. -/
theorem containing (h : Cycles k X) {u : ℂ} (hit : u ∈ X) :
    ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ ∃ a ∈ roots k,
      ∃ Y, Cycles k Y ∧ X = cycleBag p a + Y ∧ u ∈ cycleBag p a := by
  induction h with
  | nil => simp at hit
  | @cons q b qp dv hb Z tail ih =>
    rcases Multiset.mem_add.mp hit with l | r
    · exact ⟨q, qp, dv, b, hb, Z, tail, rfl, l⟩
    obtain ⟨p, pp, pd, a, ha, Y, cyc, eq, mem⟩ := ih r
    exact ⟨p, pp, pd, a, ha, _, .cons q b qp dv hb cyc,
      by rw [eq, add_left_comm], mem⟩

private theorem two_marks (ko : Odd k) (cyc : Cycles k X) (size : X.card ≤ 10)
    {u v a : ℂ} (nu : u ≠ 0) (l : u ∈ X) (r : v ∈ X) (e : u ≠ v)
    (hu : u ^ 3 = a ^ 3) (hv : v ^ 3 = a ^ 3) (absent : a ∉ X) :
    X.card = 10 ∧ X.Nodup := by
  have low {q : ℕ} {b : ℂ} (qp : q.Prime) (qd : q ∣ k) (hb : b ∈ roots k)
      (eq : b ^ q = a ^ 3 ∨ q ≠ 3) (sub : cycleBag q b ≤ X) : 5 ≤ q := by
    have nq : q ≠ 3 := by
      rintro rfl
      exact absent (Multiset.mem_of_le sub (cycle_mem qp (letter_ne_zero ko.pos.ne' hb)
        (eq.resolve_right (by simp)).symm))
    obtain ⟨j, hj⟩ := ko.of_dvd_nat qd
    have := qp.two_le
    omega
  obtain ⟨p, pp, pd, b, hb, Y, rest, eq, hit⟩ := containing cyc l
  have pu := cycle_power pp hit
  have lp : 5 ≤ p := low pp pd hb (by
    by_cases ne : p = 3
    · subst p; exact .inl (pu.symm.trans hu)
    · exact .inr ne) (by rw [eq]; exact le_self_add)
  have elsewhere : v ∉ cycleBag p b := by
    intro same
    have ratio := coprime_roots
      ((Nat.coprime_primes (by decide : Nat.Prime 3) pp).mpr (by omega))
      (z := v / u) (by rw [div_pow, hv, ← hu, div_self (pow_ne_zero 3 nu)])
      (by rw [div_pow, cycle_power pp same, ← pu, div_self (pow_ne_zero p nu)])
    exact e ((div_eq_one_iff_eq nu).mp ratio).symm
  have vY : v ∈ Y := (Multiset.mem_add.mp (eq ▸ r)).resolve_left elsewhere
  obtain ⟨q, qp, qd, c, hc, Z, _, ey, have_v⟩ := containing rest vY
  have qv := cycle_power qp have_v
  have lq : 5 ≤ q := low qp qd hc (by
    by_cases ne : q = 3
    · subst q; exact .inl (qv.symm.trans hv)
    · exact .inr ne) (by rw [eq, ey]; exact le_self_add.trans le_add_self)
  rw [eq, ey, Multiset.card_add, Multiset.card_add, card_cycleBag, card_cycleBag] at size
  obtain rfl : p = 5 := by omega
  obtain rfl : q = 5 := by omega
  have z0 : Z = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [eq, ey, z0, add_zero]
  refine ⟨by simp, Multiset.nodup_iff_count_le_one.mpr ?_⟩
  intro z
  have dis : b ^ 5 ≠ c ^ 5 := fun h => elsewhere
    (cycle_mem pp (letter_ne_zero ko.pos.ne' hb) (qv.trans h.symm))
  rw [Multiset.count_add, cycle_multiplicity pp (letter_ne_zero ko.pos.ne' hb),
    cycle_multiplicity qp (letter_ne_zero ko.pos.ne' hc)]
  split_ifs with e f <;> first | decide | exact (dis (e.symm.trans f)).elim

/-- Equality in the length-eight shortage forces distinct letters. -/
theorem missing (ko : Odd k) (dv : 3 ∣ k) {a : ℂ} (ha : a ∈ roots k)
    (letters : AllLetters k X) (size : X.card ≤ 8) (sum : X.sum = a) (miss : a ∉ X) :
    X.card = 8 ∧ X.Nodup := by
  let u := a * root 3
  let v := a * root 3 ^ 2
  let Y := u ::ₘ v ::ₘ X
  have nz := letter_ne_zero ko.pos.ne' ha
  have h := root_primitive 3 (by decide)
  have hu : u ≠ a := fun e => h.ne_one (by decide) (mul_left_cancel₀ nz
    (e.trans (mul_one a).symm))
  have hv : v ≠ a := fun e => (by decide : (2 : ℕ) ≠ 0) (h.pow_inj (by decide : 2 < 3)
    (by decide : 0 < 3) ((mul_left_cancel₀ nz (e.trans (mul_one a).symm)).trans
      (pow_zero _).symm))
  have neq : u ≠ v := fun e => (by decide : (1 : ℕ) ≠ 2) (h.pow_inj (by decide : 1 < 3)
    (by decide : 2 < 3) ((pow_one _).trans (mul_left_cancel₀ nz e)))
  have rootK : root 3 ∈ roots k := letter_of_dvd dv h.pow_eq_one
  have ok : AllLetters k Y := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact root_mul ha rootK
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact root_mul ha (letter_pow rootK)
    · exact letters z hz
  have len : Y.card ≤ 10 := by simp [Y]; omega
  have van : Y.sum = 0 := by
    have eq := cycle_sum (by decide : Nat.Prime 3) a
    rw [triangle] at eq
    simp only [Y, u, v, Multiset.sum_cons, sum]
    simpa only [Multiset.sum_cons, Multiset.sum_zero, add_zero, zero_add,
      add_comm, add_left_comm, add_assoc] using eq
  have cyc := short_zero_cycles ko (least_three ko dv) Y ok (by omega) van
  have left : u ^ 3 = a ^ 3 := by
    dsimp only [u]
    rw [mul_pow, h.pow_eq_one, mul_one]
  have right : v ^ 3 = a ^ 3 := by
    dsimp only [v]
    rw [mul_pow, pow_right_comm (root 3), h.pow_eq_one, one_pow, mul_one]
  have nu : u ≠ 0 := mul_ne_zero nz (h.ne_zero (by decide))
  obtain ⟨n, clean⟩ := two_marks ko cyc len nu (by simp [Y]) (v := v) (by simp [Y]) neq
    left right (by simp [Y, miss, Ne.symm hu, Ne.symm hv])
  simp only [Y, Multiset.card_cons] at n
  exact ⟨by omega, (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp clean).2).2⟩

end ConductorDescent.Interval.Triangles
