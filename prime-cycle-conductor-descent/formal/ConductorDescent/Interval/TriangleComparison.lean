module

public import ConductorDescent.Interval.TriangleProducts

/-!
# Comparing the three internal counts

When three pentagons lie over cube roots, their fifth powers encode
their phases modulo fifth roots. One pentagon through one gives
the required lower bound. Equality and the product condition make
the three encodings distinct, so the pentagons regroup into triangles.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

/-- Combined multiplicity of the two primitive cube roots. -/
@[expose]
noncomputable def primitive (X : Multiset ℂ) : ℕ :=
  X.count (root 3) + X.count (root 3 ^ 2)

theorem primitive_add (X Y : Multiset ℂ) : primitive (X + Y) = primitive X + primitive Y := by
  simp only [primitive, Multiset.count_add]
  omega

theorem Balanced.primitive_eq {X : Multiset ℂ} (h : Balanced X) :
    primitive X = 2 * X.count 1 := by
  have a := (root_primitive 3 (by decide)).pow_eq_one
  have b : (root 3 ^ 2) ^ 3 = 1 := by rw [pow_right_comm, a, one_pow]
  rw [primitive, h _ _ (a.trans (one_pow 3).symm), h _ _ (b.trans (one_pow 3).symm), two_mul]

private def number (a b c x : Fin 3) : ℕ :=
  (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0)

private theorem residue_test : ∀ a b c : Fin 3, 1 ≤ number a b c 0 →
    number a b c 2 + number a b c 1 ≤ 2 * number a b c 0 ∧
    (number a b c 2 + number a b c 1 = 2 * number a b c 0 →
      number a b c 0 = 1 ∧
      (a.val + b.val + c.val ≡ 0 [MOD 3] → ∀ x, number a b c x = 1)) := by decide

private theorem cubic_tag {z : ℂ} (e : z ^ 3 = 1) :
    ∃ i : Fin 3, z = root 3 ^ i.val := by
  obtain ⟨i, hi, eq⟩ := (root_primitive 3 (by decide)).eq_pow_of_pow_eq_one e
  exact ⟨⟨i, hi⟩, eq.symm⟩

variable {b c d : ℂ}

private theorem count_tag (hb : b ≠ 0) {i : Fin 3} (eq : b ^ 5 = root 3 ^ i.val)
    {z : ℂ} {x : Fin 3} (h : z ^ 5 = root 3 ^ x.val) :
    (cycleBag 5 b).count z = if x = i then 1 else 0 := by
  have iff : root 3 ^ x.val = root 3 ^ i.val ↔ x = i :=
    ⟨fun a => Fin.ext ((root_primitive 3 (by decide)).pow_inj x.isLt i.isLt a),
      fun a => by rw [a]⟩
  simp only [cycle_multiplicity (by decide : Nat.Prime 5) hb, eq, h, iff]

private theorem regroup (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (eb : (b ^ 5) ^ 3 = 1) (ec : (c ^ 5) ^ 3 = 1) (ed : (d ^ 5) ^ 3 = 1)
    {X : Multiset ℂ} (eq : X = cycleBag 5 b + cycleBag 5 c + cycleBag 5 d)
    (uniform : ∀ z : ℂ, (z ^ 5) ^ 3 = 1 → X.count z = 1) : Balanced X := by
  have none (u : ℂ) (ne : (u ^ 5) ^ 3 ≠ 1) : X.count u = 0 := by
    have miss {v : ℂ} (e : (v ^ 5) ^ 3 = 1) : u ^ 5 ≠ v ^ 5 :=
      fun h => ne (h.symm ▸ e)
    simp only [eq, Multiset.count_add, cycle_multiplicity (by decide : Nat.Prime 5) hb,
      cycle_multiplicity (by decide : Nat.Prime 5) hc,
      cycle_multiplicity (by decide : Nat.Prime 5) hd,
      ite_eq_right (miss eb), ite_eq_right (miss ec), ite_eq_right (miss ed), add_zero]
  intro u v same
  have match_power : (u ^ 5) ^ 3 = (v ^ 5) ^ 3 := by
    rw [pow_right_comm, same, pow_right_comm]
  by_cases hu : (u ^ 5) ^ 3 = 1
  · exact (uniform u hu).trans (uniform v (match_power.symm.trans hu)).symm
  · exact (none u hu).trans (none v (fun h => hu (match_power.trans h))).symm

theorem compare_pentagons (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (eb : (b ^ 5) ^ 3 = 1) (ec : (c ^ 5) ^ 3 = 1) (ed : (d ^ 5) ^ 3 = 1)
    {X : Multiset ℂ} (eq : X = cycleBag 5 b + cycleBag 5 c + cycleBag 5 d)
    (hit : 1 ≤ X.count 1) :
    primitive X ≤ 2 * X.count 1 ∧
    (primitive X = 2 * X.count 1 → X.count 1 = 1 ∧ (X.prod = 1 → Balanced X)) := by
  obtain ⟨i, hi⟩ := cubic_tag eb
  obtain ⟨j, hj⟩ := cubic_tag ec
  obtain ⟨l, hl⟩ := cubic_tag ed
  have counts {z : ℂ} {x : Fin 3} (h : z ^ 5 = root 3 ^ x.val) :
      X.count z = number i j l x := by
    rw [eq, Multiset.count_add, Multiset.count_add, count_tag hb hi h, count_tag hc hj h,
      count_tag hd hl h]
    rfl
  have e0 := counts (z := 1) (x := 0) (by simp)
  have e1 := counts (z := root 3) (x := 2)
    (pow_eq_pow_of_modEq (by decide) (root_primitive 3 (by decide)).pow_eq_one)
  have e2 := counts (z := root 3 ^ 2) (x := 1)
    (by
      rw [← pow_mul]
      exact pow_eq_pow_of_modEq (by decide) (root_primitive 3 (by decide)).pow_eq_one)
  rw [primitive, e0, e1, e2]
  rw [e0] at hit
  obtain ⟨ge, iff⟩ := residue_test i j l hit
  refine ⟨ge, fun h => ⟨(iff h).1, fun prod => ?_⟩⟩
  rw [eq, Multiset.prod_add, Multiset.prod_add, pentagon_product, pentagon_product,
    pentagon_product, hi, hj, hl, ← pow_add, ← pow_add] at prod
  have ne : i.val + j.val + l.val ≡ 0 [MOD 3] :=
    Nat.modEq_zero_iff_dvd.mpr ((root_primitive 3 (by decide)).dvd_of_pow_eq_one _ prod)
  refine regroup hb hc hd eb ec ed eq fun z hz => ?_
  obtain ⟨x, hx⟩ := cubic_tag hz
  exact (counts hx).trans ((iff h).2 ne x)

end ConductorDescent.Interval.Triangles
