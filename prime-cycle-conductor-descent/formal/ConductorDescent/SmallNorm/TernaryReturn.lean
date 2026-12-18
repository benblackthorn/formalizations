module

public import ConductorDescent.SmallNorm.TernaryCandidate
import ConductorDescent.SmallNorm.ProjectedCompanions
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.PowerPartition
import ConductorDescent.SmallNorm.FifteenthFactor

/-!
# Returning from a ternary reading to the original row

Template zero has three copies of one phase and four of each
other phase. Its sum is the negative of its first phase.
For a reading of the seventh powers this excludes each signed
shape except the three triangles with a punctured triangle.
The same shape is then available for the original row.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {A : G → ℂ} {k : ℕ}

private def baseColour (i : Fin 11) := if i.val < 3 then 0 else if i.val < 7 then 1 else 2

omit [Fintype G] in
private theorem base_eq {A : G → ℂ} (c : Candidate A) (zero : c.n = 0) (i : Fin 11) :
    fromSite c.e c.x A (reading i) = c.H 0 * c.w ^ baseColour (c.p i) := by
  have mem := c.listed
  rw [zero, show settings 0 = [0] by decide +kernel, List.mem_singleton] at mem
  have row : ∀ j : Fin 11, valueAt 0 0 j.val = baseColour j := by decide +kernel
  have low : baseColour (c.p i) < 3 := by unfold baseColour; split_ifs <;> decide
  rw [c.letter, zero, mem, row, symbol, Nat.div_eq_of_lt (show baseColour (c.p i) < 15 by omega),
    Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low]
  simp

theorem Candidate.basic (c : Candidate A) (zero : c.n = 0) :
    rowSum A = -c.H 0 ∧ ∀ y, A y ^ 3 = c.H 0 ^ 3 := by
  let f := reading.trans (c.e.trans (Equiv.mulLeft c.x))
  have eq (i : Fin 11) : A (f i) = c.H 0 * c.w ^ baseColour (c.p i) := base_eq c zero i
  constructor
  · rw [rowSum, ← Equiv.sum_comp f]
    simp only [eq]
    rw [Equiv.sum_comp c.p (fun i => c.H 0 * c.w ^ baseColour i)]
    have sum : ∀ z w : ℂ, (∑ i : Fin 11, z * w ^ baseColour i) = z * (3 + 4*w + 4*w^2) := by
      intro z w
      norm_num [Fin.sum_univ_succ, baseColour]
      ring
    rw [sum]
    linear_combination 4 * c.H 0 * third_relation c.third
  intro y
  obtain ⟨i, rfl⟩ := f.surjective y
  rw [eq, mul_pow, letter_pow c.third.pow_eq_one, mul_one]

private theorem far_sum {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a + 7 * b‖ ≠ 1 := by
  have h := norm_sub_le (a + 7 * b) a
  rw [add_sub_cancel_left, norm_mul, hb, ha] at h
  intro e
  rw [e] at h
  norm_num at h

omit [Group G] in
private theorem projection_at_zero (ho : Odd k) (dvd : 3 ∣ k) (h : Shape k (rowBag A))
    {x : ℂ} (hx : x ∈ roots k) (s : rowSum (fun i => A i ^ 7) = -x) :
    Projected k (rowBag A) ∧ x = 1 := by
  have three := (by decide : Nat.Prime 3)
  have five := (by decide : Nat.Prime 5)
  have seven := (by decide : Nat.Prime 7)
  have power (a : ℂ) (ha : a ∈ roots k) : ‖a ^ 7‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (letter_pow ha) ho.pos.ne'
  have ne : (1 : ℂ) ≠ -x := by
    intro e
    have nx : x = -1 := by rw [e, neg_neg]
    have h1 : (-1 : ℂ) ^ k = 1 := nx ▸ hx
    rw [ho.neg_one_pow] at h1
    norm_num at h1
  have norm : ‖-x‖ = 1 := by rw [norm_neg, Complex.norm_eq_one_of_pow_eq_one hx ho.pos.ne']
  have s : ((rowBag A).map (· ^ 7)).sum = -x := by
    rw [rowBag, Multiset.map_map]
    exact s
  have collapse (a : ℂ) : ((cycleBag 7 a).map (· ^ 7)).sum = 7 * a ^ 7 := by
    rw [cycle_repeat seven (dvd_refl 7), Multiset.sum_replicate, nsmul_eq_mul]
    norm_num
  cases h with
  | triangles ha hb hc form =>
    refine ⟨.triangles ha hb hc form, ?_⟩
    simp only [form, Multiset.map_add, Multiset.sum_add,
      puncture_power (q := 7) three dvd (one_pow k) (by decide), one_pow,
      off_block (q := 7) three dvd ha (by decide), off_block (q := 7) three dvd hb (by decide),
      off_block (q := 7) three dvd hc (by decide), add_zero] at s
    exact (neg_inj.mp s).symm
  | fifth fd _ ha form =>
    rw [form, Multiset.map_add, Multiset.sum_add, puncture_power five fd (one_pow k) (by decide),
      one_pow, collapse] at s
    exact (far_sum (by simp : ‖(-1 : ℂ)‖ = 1) (power _ ha) (s.symm ▸ norm)).elim
  | seventh fd _ ha form =>
    have p : ((puncture 7 1).map (· ^ 7)).sum = 6 := by
      have e := collapse 1
      rw [← recover_puncture seven, Multiset.map_cons, Multiset.sum_cons, one_pow] at e
      linear_combination e
    rw [form, Multiset.map_add, Multiset.sum_add, p, off_block five fd ha (by decide),
      add_zero] at s
    rw [← s] at norm
    norm_num at norm
  | mixed _ ha hb form =>
    rw [form, Multiset.map_cons, Multiset.map_add, Multiset.sum_cons, Multiset.sum_add,
      one_pow, off_block (q := 7) three dvd ha (by decide), zero_add, collapse] at s
    exact (far_sum norm_one (power _ hb) (s.symm ▸ norm)).elim
  | pentagons fd ha hb form =>
    rw [form, Multiset.map_cons, Multiset.map_add, Multiset.sum_cons, Multiset.sum_add,
      one_pow, off_block five fd ha (by decide), off_block five fd hb (by decide),
      add_zero, add_zero] at s
    exact (ne s).elim
  | exceptional fd ha form =>
    have hw := root_primitive 3 (by decide)
    have hwk := letter_of_dvd dvd hw.pow_eq_one
    have e : root 3 ^ 7 = root 3 := by
      rw [← mod_power hw 7, show 7 % 3 = 1 from rfl, pow_one]
    rw [form, Multiset.map_add, Multiset.sum_add, Multiset.map_add, Multiset.sum_add,
      off_block (q := 7) three dvd ha (by decide), add_zero, puncture_power five fd hwk (by decide),
      puncture_power five fd (letter_pow hwk) (by decide), pow_right_comm (root 3) 2 7, e] at s
    exfalso
    apply ne
    linear_combination s + third_relation hw

theorem at_zero (ho : Odd k) (least : 3 = k.minFac) (row : IsRow k A)
    (form : Shape k (rowBag A)) (c : Candidate (fun i => A i ^ 7)) (zero : c.n = 0) :
    Projected k (rowBag A) ∧ IsRow 21 A ∧ rowSum (fun i => A i ^ 7) = -1 := by
  obtain ⟨sum, power⟩ := c.basic zero
  have first : c.H 0 ∈ roots k := by
    have e := base_eq c zero 0
    rw [c.zero, show baseColour 0 = 0 from rfl, pow_zero, mul_one] at e
    rw [← e]
    exact letter_pow (row _)
  obtain ⟨proj, eq⟩ := projection_at_zero ho (least.symm ▸ Nat.minFac_dvd k) form first sum
  rw [eq] at power sum
  exact ⟨proj, fun i => by
    change A i ^ 21 = 1
    rw [show 21 = 7 * 3 from rfl, pow_mul, power, one_pow], sum⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
