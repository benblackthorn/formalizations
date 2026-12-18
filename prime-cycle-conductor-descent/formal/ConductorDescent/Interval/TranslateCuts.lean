module

public import ConductorDescent.Interval.SingleCuts
public import ConductorDescent.Interval.DifferenceSet

/-!
# Cancelling a translated pair of supports

Along an odd cycle of left multiplication a function cannot alternate
in sign modulo an odd prime unless it vanishes. Apply this twice to
exclude a support made of a set and one disjoint right translate.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] {P Q X : Finset G}

theorem cuts_union (dis : Disjoint P Q) (T : Finset G) (t : G) :
    cuts (P ∪ Q) T t = cuts P T t + cuts Q T t := by
  rw [cuts_from, cuts_from, cuts_from, sum_union dis]

theorem cuts_target (dis : Disjoint P Q) (T : Finset G) (t : G) :
    cuts T (P ∪ Q) t = cuts T P t + cuts T Q t := by
  rw [← cuts_inv, cuts_union dis, cuts_inv, cuts_inv]

theorem cuts_translate {t : G} (eq : P.image (· * t) = Q) (X : Finset G) (s : G) :
    cuts Q X s = cuts P X (t * s) := by
  have inj : Function.Injective (fun x : G => x * t) := fun _ _ h => mul_right_cancel h
  rw [← eq, cuts_from, cuts_from, sum_image inj.injOn]
  simp only [mul_assoc]

variable [Fintype G]

private theorem alternate (po : Odd p) (n : Fintype.card G = 4 * p - 1)
    (f : G → ℕ) (t : G) (alt : ∀ s, p ∣ f s + f (t * s)) (s : G) : p ∣ f s := by
  have shift (x : G) : f (t * (t * x)) ≡ f x [MOD p] := by
    apply Nat.ModEq.add_left_cancel' (f (t * x))
    have h := Nat.modEq_zero_iff_dvd.mpr (alt x)
    rw [Nat.add_comm] at h
    exact (Nat.modEq_zero_iff_dvd.mpr (alt (t * x))).trans h.symm
  have step (k : ℕ) : f (t ^ (2 * k) * s) ≡ f s [MOD p] := by
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, pow_add, sq, mul_assoc, mul_assoc]
      exact (shift _).trans ih
  have h := step (2 * p)
  have pos := po.pos
  rw [show 2 * (2 * p) = Fintype.card G + 1 by omega, pow_succ, pow_card_eq_one, one_mul] at h
  apply (Nat.coprime_two_right.mpr po).dvd_of_dvd_mul_left
  rw [two_mul]
  exact Nat.modEq_zero_iff_dvd.mp
    (((Nat.ModEq.refl _).add h.symm).trans (Nat.modEq_zero_iff_dvd.mpr (alt s)))

/-- Suppose `p` is odd and greater than one and the group has order `4 * p - 1`.
If every intersection of a support with a right translate has size divisible by `p`,
the support cannot consist of a `p`-set and one disjoint right translate. -/
theorem not_translated (po : Odd p) (lo : 2 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (a : P.card = p) (dis : Disjoint P Q) (union : P ∪ Q = X)
    (dvd : ∀ t, p ∣ cuts X X t) {t : G} (eq : P.image (· * t) = Q) : False := by
  have cancel (T : Finset G) (h : ∀ s, p ∣ cuts X T s) : ∀ s, p ∣ cuts P T s := by
    apply alternate po n _ t
    intro s
    simpa only [← union, cuts_union dis, cuts_translate eq] using h s
  have first := cancel X dvd
  have second : ∀ s, p ∣ cuts X P s := by
    intro s
    rw [← cuts_inv]
    exact first _
  have non : P.Nonempty := card_pos.mp (by omega)
  exact single_cuts lo (end_coprime n).1 a.le a.le non non (cancel P second)

end ConductorDescent.Interval
