module

public import ConductorDescent.Further.Range.Outside

/-!
# One exceptional prime in a cycle partition

Divisibility by the ordinary length rules out the second prime
on any list of size less than the product of the two primes.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

/-- At most one prime can occur among the lengths
different from the specified length. -/
@[expose]
def Alone (k r : ℕ) (X : Multiset ℂ) : Prop :=
  ∀ q, Nat.Prime q → q ∣ k → q ≠ r → ∀ a ∈ roots k, cycleBag q a ≤ X →
    ∀ s, Nat.Prime s → s ∣ k → s ≠ r → ∀ b ∈ roots k, cycleBag s b ≤ X → q = s

theorem alone_power (ko : Odd k) (least : p = k.minFac)
    (rp : r.Prime) (few : (powerImage r X).card ≤ 2 * p) : Alone k r X := by
  intro q qp qd diff a ha sa s sp sd ne b hb sb
  exact one_outside ko least few qp qd (fun l => diff ((Nat.prime_dvd_prime_iff_eq qp rp).mp l))
    sp sd (fun l => ne ((Nat.prime_dvd_prime_iff_eq sp rp).mp l)) ha hb sa sb

theorem alone_product (hk : k ≠ 0) (least : p = k.minFac)
    (qp : q.Prime) (rp : r.Prime) (few : (powerImage (r * q) X).card < p) :
    Alone k r X := by
  have only (s) (sp : Nat.Prime s) (dv : s ∣ k) (ne : s ≠ r)
      (a) (ha : a ∈ roots k) (sa : cycleBag s a ≤ X) : s = q := by
    rcases sp.dvd_mul.mp (force_prime hk least few sp dv ha sa) with u | v
    · exact (ne ((Nat.prime_dvd_prime_iff_eq sp rp).mp u)).elim
    exact (Nat.prime_dvd_prime_iff_eq sp qp).mp v
  intro u up ud un a ha sa v vp vd vn b hb sb
  exact (only u up ud un a ha sa).trans (only v vp vd vn b hb sb).symm

private theorem restrict_lengths (cyc : LengthCycles k (· ≠ r) X)
    (only : ∀ s, Nat.Prime s → s ∣ k → s ≠ r → ∀ a ∈ roots k, cycleBag s a ≤ X → s = q) :
    Uniform k q X := by
  induction cyc with
  | nil => exact .nil
  | cons s a sp sd ha ne _ ih =>
    exact .cons s a sp sd ha (only s sp sd ne a ha le_self_add)
      (ih fun t tp td tn b hb sb => only t tp td tn b hb (sb.trans le_add_self))

theorem two_parts (only : Alone k r X) (cyc : Cycles k X) :
    Uniform k r X ∨ ∃ q Y Z, Nat.Prime q ∧ q ∣ k ∧ q ≠ r ∧ X = Y + Z ∧
      Uniform k r Y ∧ Uniform k q Z ∧ 0 < Z.card := by
  obtain ⟨Y, Z, rfl, left, right⟩ := separate_cycles cyc (· = r)
  cases right with
  | nil => exact .inl (by rwa [add_zero])
  | @cons q a qp qd ha diff W tail =>
    have sub : cycleBag q a ≤ Y + (cycleBag q a + W) := le_self_add.trans le_add_self
    refine .inr ⟨q, Y, _, qp, qd, diff, rfl, left,
      LengthCycles.cons (P := (· = q)) q a qp qd ha rfl (restrict_lengths tail ?_), ?_⟩
    · intro s sp sd ne b hb sb
      exact (only q qp qd diff a ha sub s sp sd ne b hb
        ((sb.trans le_add_self).trans le_add_self)).symm
    rw [Multiset.card_add, card_cycleBag]
    exact Nat.add_pos_left qp.pos _

theorem no_second (least : p = k.minFac) (rp : r.Prime) (rd : r ∣ k)
    (only : Alone k r X) (cyc : Cycles k X) (div : r ∣ X.card) (short : X.card < p ^ 2) :
    Uniform k r X := by
  rcases two_parts only cyc with h | ⟨q, Y, Z, qp, qd, diff, rfl, left, right, pos⟩
  · exact h
  have cop := (Nat.coprime_primes qp rp).mpr diff
  rw [Multiset.card_add] at div short
  have big := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd right.divides
    ((Nat.dvd_add_iff_right left.divides).mpr div))
  have cap := Nat.mul_le_mul (Nat.minFac_le_of_dvd qp.two_le qd)
    (Nat.minFac_le_of_dvd rp.two_le rd)
  rw [least, sq] at short
  omega


end ConductorDescent.Further.Range
