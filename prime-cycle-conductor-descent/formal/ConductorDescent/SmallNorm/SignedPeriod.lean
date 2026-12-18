module

public import ConductorDescent.SmallNorm.SignedTen
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.SmallNorm.PowerPeriods

/-!
# Periods and powers of short rows

Powers prime to fifteen permute the unscaled third and fifth roots. They
preserve the three short forms, hence also the unit modulus of
the sum. A period of a row of unit sum modulus would give an
integral sum of roots whose square modulus is the reciprocal
of the period order squared.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {t : G} {k q : ℕ} {A : G → ℂ} {X : Multiset ℂ}

variable {m : ℕ}

private theorem powered_cycle (qp : q.Prime) (cop : Nat.Coprime m q) (a : ℂ) :
    (cycleBag q a).map (· ^ m) = cycleBag q (a ^ m) := by
  let : NeZero q := ⟨qp.ne_zero⟩
  conv_rhs => rw [cycle_generator ((root_primitive q qp.ne_zero).pow_of_coprime m cop)]
  rw [cycleBag, rowBag, rowBag, Multiset.map_map]
  simp only [Function.comp_def, mul_pow, pow_right_comm (root q) _ m]

private theorem powered_puncture (qp : q.Prime) (cop : Nat.Coprime m q) :
    (puncture q 1).map (· ^ m) = puncture q 1 := by
  have h := powered_cycle qp cop 1
  rw [one_pow, ← recover_puncture qp, Multiset.map_cons, one_pow, Multiset.cons_inj_right] at h
  exact h

omit [Group G] in
theorem ShortRow.power_into {l : ℕ} (ct : m.Coprime 3) (cf : m.Coprime 5)
    (third : 3 ∣ k → 3 ∣ l) (fifth : 5 ∣ k → 5 ∣ l)
    (image : ∀ z ∈ roots k, z ^ m ∈ roots l)
    (form : ShortRow k (rowBag A)) :
    ShortRow l (rowBag (fun x => A x ^ m)) := by
  have map : rowBag (fun x => A x ^ m) = (rowBag A).map (· ^ m) := by
    rw [rowBag, rowBag, Multiset.map_map]
    rfl
  rw [map]
  cases form with
  | positive cycles eq =>
    obtain ⟨dv, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, rfl⟩ := cycles
    simp only [eq, Multiset.map_cons, one_pow, Multiset.map_add,
      powered_cycle (by decide : Nat.Prime 3) ct]
    exact .positive ⟨third dv, _, image _ ha, _,
      ⟨third dv, third dv, _, image _ hb, _, image _ hc, rfl⟩, rfl⟩ rfl
  | third cycles eq =>
    obtain ⟨dv, fd, a, ha, b, hb, rfl⟩ := cycles
    simp only [eq, Multiset.map_add, powered_puncture (by decide : Nat.Prime 3) ct,
      powered_cycle (by decide : Nat.Prime 3) ct,
      powered_cycle (by decide : Nat.Prime 5) cf]
    exact .third ⟨third dv, fifth fd, _, image _ ha, _, image _ hb, rfl⟩ rfl
  | fifth fd cycles eq =>
    obtain ⟨dv, _, a, ha, b, hb, rfl⟩ := cycles
    simp only [eq, Multiset.map_add, powered_puncture (by decide : Nat.Prime 5) cf,
      powered_cycle (by decide : Nat.Prime 3) ct]
    exact .fifth (fifth fd)
      ⟨third dv, third dv, _, image _ ha, _, image _ hb, rfl⟩ rfl

omit [Group G] in
theorem ShortRow.power_of_coprime (ct : m.Coprime 3) (cf : m.Coprime 5)
    (form : ShortRow k (rowBag A)) :
    ShortRow k (rowBag (fun x => A x ^ m)) :=
  form.power_into ct cf id id (fun _ hz => letter_pow hz)

omit [Group G] in
theorem ShortRow.power (form : ShortRow k (rowBag A)) :
    ShortRow k (rowBag (fun x => A x ^ 11)) :=
  form.power_of_coprime (by decide) (by decide)

theorem ShortRow.unit (form : ShortRow k X) : ‖X.sum‖ = 1 := by
  have punctured {p : ℕ} (pp : p.Prime) : (puncture p 1).sum = -1 := by
    have h := cycle_sum pp (1 : ℂ)
    rw [← recover_puncture pp, Multiset.sum_cons] at h
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  cases form with
  | positive cycles eq =>
    obtain ⟨_, a, _, _, ⟨_, _, b, _, c, _, rfl⟩, rfl⟩ := cycles
    simp [eq, cycle_sum (by decide : Nat.Prime 3)]
  | third cycles eq =>
    obtain ⟨_, _, a, _, b, _, rfl⟩ := cycles
    simp [eq, punctured (by decide : Nat.Prime 3), cycle_sum (by decide : Nat.Prime 3),
      cycle_sum (by decide : Nat.Prime 5)]
  | fifth _ cycles eq =>
    obtain ⟨_, _, a, _, b, _, rfl⟩ := cycles
    simp [eq, punctured (by decide : Nat.Prime 5), cycle_sum (by decide : Nat.Prime 3)]

theorem no_period (hk : 0 < k) (row : IsRow k A) (unit : ‖rowSum A‖ = 1)
    (ne : t ≠ 1) (fixed : ∀ x, A x = A (x * t)) : False := by
  let n := orderOf t
  let S := rowBag A
  have divides (z : ℂ) : n ∣ S.count z := by
    have h := period_label (A := A) (m := 1) (t := t) (fun x => by simp only [pow_one, fixed x]) z
    simpa [Interval.powerCount] using h
  let y := ∑ a ∈ S.toFinset, (S.count a / n) • a
  have mem : y ∈ AddSubgroup.closure (roots k) := by
    apply AddSubgroup.sum_mem
    intro a ha
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure
      (letters_rowBag _ row _ (Multiset.mem_toFinset.mp ha))) _
  have scale : (n : ℂ) * y = rowSum A := by
    change (n : ℂ) * y = S.sum
    unfold y
    rw [← nsmul_eq_mul, smul_sum]
    simp only [← mul_smul, Nat.mul_div_cancel' (divides _)]
    simpa using (Finset.sum_multiset_map_count S id).symm
  have nz : y ≠ 0 := by
    intro h
    simp [← scale, h] at unit
  have bound := support_bound hk (fun _ : Fin (n * n) => y) (fun _ => mem) (n := 1) (by
    have eq : rowSum A * star (rowSum A) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
      norm_num
    rw [← scale, star_mul', star_natCast, mul_mul_mul_comm] at eq
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_one]
    exact eq)
  rw [filter_true_of_mem (fun _ _ => nz), card_univ, Fintype.card_fin] at bound
  have one : n = 1 := by
    have pos : 0 < n := orderOf_pos t
    nlinarith
  exact ne (orderOf_eq_one_iff.mp one)

end ConductorDescent.SmallNorm.Time.Ten
