module

public import ConductorDescent.Interval.SevenSums
import ConductorDescent.Interval.Parameters

/-!
# Inconsistency of the two marked products

At each nonidentity lag either both marked positions map to marked
positions, or the two outward targets have different nontrivial
labels and their seventh-power products agree. The first condition
makes the marked pair antipodal. The second then makes its quotient
equal to its inverse.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

open scoped Classical

universe w

variable {G : Type w} [Group G] [Fintype G]
variable {u v : G} {A : G → ℂ} {a b : ℂ}

private theorem dichotomy {x y c d : ℂ} (dir : MarkedDirections a b)
    (hx : x = 1 ∨ x = a ∨ x = b) (hy : y = 1 ∨ y = a ∨ y = b)
    (hc : c ^ 3 = 1) (hd : d ^ 3 = 1)
    (eq : (if x = a then c else 0) + (if y = a then d else 0) =
      (if x = b then c else 0) + (if y = b then d else 0)) :
    (x = 1 ∧ y = 1) ∨ (x ≠ 1 ∧ y ≠ 1 ∧ c = d) := by
  have nc := letter_ne_zero (by decide : 3 ≠ 0) hc
  have nd := letter_ne_zero (by decide : 3 ≠ 0) hd
  have sum : c + d ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, show (-d) ^ 3 = -(d ^ 3) by ring, hd] at hc
    norm_num at hc
  obtain ⟨ha, hb, ab, _⟩ := dir
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [ha, hb, ab, Ne.symm ha, Ne.symm hb, Ne.symm ab, nc, nd, Ne.symm nc, Ne.symm nd,
      sum, Ne.symm sum] at eq ⊢ <;> first | exact eq | exact eq.symm

private theorem force (n : Fintype.card G = 8) (hA : IsRow 21 A) (labels : MarkedLabels A a b)
    (dir : MarkedDirections a b) (uv : u ≠ v) (hu : A u ^ 3 = 1)
    (hv : A v ^ 3 = 1) (diff : A u ≠ A v)
    (only : ∀ x, A x ^ 3 = 1 → x = u ∨ x = v)
    (balance : ∀ t, t ≠ 1 → contributionAt A u t a + contributionAt A v t a =
      contributionAt A u t b + contributionAt A v t b) : False := by
  have pow (x y) : (A x ^ 7 / A y ^ 7) ^ 3 = 1 :=
    root_div ((pow_mul _ 7 3).symm.trans (hA x)) ((pow_mul _ 7 3).symm.trans (hA y))
  have rule (t) (ne : t ≠ 1) :=
    dichotomy dir (labels.1 (u * t)) (labels.1 (v * t)) (pow u (u * t)) (pow v (v * t))
      (balance t ne)
  let s := u⁻¹ * v
  have us : u * s = v := mul_inv_cancel_left _ _
  have sn : s ≠ 1 := fun e => uv ((mul_one u).symm.trans
    ((congrArg (u * ·) e.symm).trans us))
  have vs : v * s = u := by
    have act := rule s sn
    rw [us, hv] at act
    have other := (act.resolve_right (fun h => h.1 rfl)).2
    exact (only _ other).resolve_right (fun e => sn (mul_left_cancel (e.trans (mul_one v).symm)))
  have outside : ∃ x, x ≠ u ∧ x ≠ v := by
    by_contra! h
    have sub : univ ⊆ ({u, v} : Finset G) := by
      intro x _
      simp [or_iff_not_imp_left]
      exact h x
    have lt := card_le_card sub
    simp [uv, n] at lt
  obtain ⟨x, xu, xv⟩ := outside
  let t := u⁻¹ * x
  have ut : u * t = x := mul_inv_cancel_left _ _
  have tn : t ≠ 1 := fun h => xu (ut.symm.trans ((congrArg (u * ·) h).trans (mul_one _)))
  have stn : s * t ≠ 1 := by
    intro e
    have z : v * (s * t) = x := by rw [← mul_assoc, vs, ut]
    exact xv (z.symm.trans ((congrArg (v * ·) e).trans (mul_one _)))
  have xc : A x ^ 3 ≠ 1 := fun e => (only _ e).elim xu xv
  have a1 := rule t tn
  have a2 := rule (s * t) stn
  rw [ut] at a1
  rw [← mul_assoc u s t, ← mul_assoc v s t, us, vs, ut] at a2
  have eq (z : ℂ) (e : z ^ 3 = 1) : z ^ 7 = z := by
    rw [show 7 = 3 * 2 + 1 by decide, pow_succ, pow_mul, e, one_pow, one_mul]
  have f := (a1.resolve_left (fun h => xc h.1)).2.2
  have g := (a2.resolve_left (fun h => xc h.2)).2.2
  rw [eq _ hu, eq _ hv] at f g
  have nz (y) : A y ^ 7 ≠ 0 := pow_ne_zero _ (letter_ne_zero (by decide : 21 ≠ 0) (hA y))
  have k := (div_eq_div_iff (nz x) (nz (v * t))).mp f
  have l := (div_eq_div_iff (nz (v * t)) (nz x)).mp g
  have squares : A u ^ 2 = A v ^ 2 := by
    apply mul_right_cancel₀ (nz x)
    rw [pow_two, pow_two, mul_assoc, l, mul_left_comm, k, mul_assoc]
  exact diff (mul_left_cancel₀ (pow_ne_zero 2 (letter_ne_zero (by decide : 21 ≠ 0) (hA u)))
    ((pow_succ _ 2).symm.trans (hu.trans (hv.symm.trans
      ((pow_succ _ 2).trans (congrArg (· * A v) squares.symm))))))

theorem marked_impossible (n : Fintype.card G = 8) {B : G → ℂ}
    (hA : IsRow 21 A) (hB : IsRow 15 B)
    (lag : ∀ t, t ≠ 1 → autocorrelation A t + autocorrelation B t = -2)
    (ha : a ^ 7 = 1) (hb : b ^ 7 = 1)
    (labels : MarkedLabels A a b) (dir : MarkedDirections a b) : False := by
  obtain ⟨_, _, uv, hu, hv, diff, only⟩ := labels.2 dir.1 dir.2.1
  exact force n hA labels dir uv hu hv diff only
    (marked_balance hA hB lag ha hb labels dir uv hu hv only)

end ConductorDescent.Interval.Triangles
