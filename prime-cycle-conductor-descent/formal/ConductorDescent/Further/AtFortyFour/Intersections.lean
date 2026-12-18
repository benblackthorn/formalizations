module

public import ConductorDescent.Further.AtFortyFour.Orthogonal

/-!
# Intersections of translates of nonzero digit masks

On the p possible residues the binomial basis is triangular. Inverting
in each coordinate turns the vanishing moments into divisibility of
the intersection counts by p.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {p n : ℕ} {G : Type*} [Fintype G]

private theorem invert_moments (hp : p.Prime) (v : G → ℕ) (w : G → ZMod p)
    (zero : ∀ k < p, ∑ x, coeffAt p k (v x) * w x = 0)
    (r : ℕ) (pos : 0 < r) (small : r < p) :
    ∑ x, (if v x % p = r then w x else 0) = 0 := by
  have h : ∑ i ∈ range p, ((i.choose r : ZMod p) *
      ∑ x, if v x % p = i then w x else 0) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ (zero r small)
    apply Finset.sum_congr rfl
    intro x _
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, ite_eq_left (Nat.mod_lt _ hp.pos)]
    rw [coeffAt, ite_eq_right pos.ne', choose_digit hp (v x) small]
  rw [sum_eq_single_of_mem r (mem_range.mpr small), Nat.choose_self, Nat.cast_one,
    one_mul] at h
  · exact h
  intro j mem ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [Nat.choose_eq_zero_of_lt lt, Nat.cast_zero, zero_mul]
  rw [invert_moments hp v w zero j (pos.trans gt) (mem_range.mp mem), mul_zero]
termination_by p-r

theorem isolate (hp : p.Prime) (v : G → ℕ) (w : G → ZMod p)
    (zero : ∀ k < p, ∑ x, coeffAt p k (v x) * w x = 0)
    (r : ZMod p) (ne : r ≠ 0) :
    ∑ x, (if (v x : ZMod p) = r then w x else 0) = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine Eq.trans ?_ (invert_moments hp v w zero r.val (ZMod.val_pos.mpr ne) r.val_lt)
  apply Finset.sum_congr rfl
  intro x _
  simp only [← ZMod.val_natCast, (ZMod.val_injective p).eq_iff]

variable [CommGroup G]

/-- The first base-`p` digit of the higher row’s exponent at a time site. -/
@[expose]
def digit (H : Higher p n G) (x : G) : ZMod p := (H.high x).val

theorem intersection (H : Higher p n G) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (t : G) :
    p ∣ (univ.filter fun x => digit H x = a ∧ digit H (x*t) = b).card := by
  let v := fun x => p ^ (n+2) - (H.high (x*t)).val
  let w := fun x => if digit H x = a then (1 : ZMod p) else 0
  have van (j : ℕ) (hj : j < p) : ∑ x, coeffAt p j (v x) * w x = 0 := by
    have h := isolate H.prime (fun x => (H.high x).val) (fun x => coeffAt p j (v x))
      (fun i hi => binomial_overlap H hi hj t) a ha
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro x _
    dsimp [w, digit]
    by_cases e : ((H.high x).val : ZMod p) = a <;> simp [e]
  have key := isolate H.prime v w van (-b) (neg_ne_zero.mpr hb)
  have sub (x : G) : (v x : ZMod p) = -digit H (x*t) := by
    unfold v
    rw [Nat.cast_sub (H.high (x*t)).isLt.le, Nat.cast_pow,
      ZMod.natCast_self, zero_pow (Nat.succ_ne_zero _), zero_sub]
    rfl
  simp only [sub, neg_inj, w, ← ite_and] at key
  rw [← ZMod.natCast_eq_zero_iff, ← Finset.sum_boole]
  convert key using 2
  simp [and_comm]

end ConductorDescent.FortyFour
