module

public import ConductorDescent.Interval.Peak.Complement
import Mathlib.Tactic.Linarith

/-!
# Bounding the other contribution by its total mass
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

variable {S T B X Y : Finset G}

omit [Group G] in
private theorem zeros (p : ℕ) (pos : 0 < p) (f : G → ℕ) (k : ℕ)
    (sum : ∑ t, f t ≤ p*k) (dv : ∀ t, p ∣ f t) :
    Fintype.card G ≤ (univ.filter fun t => f t = 0).card + k := by
  let U := univ.filter fun t => f t ≠ 0
  have sup : U.card ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ pos
    refine le_trans ?_ sum
    rw [mul_comm]
    have part : ∑ t ∈ U, f t = ∑ t, f t := by
      exact sum_subset (subset_univ _) (fun t _ ht => by simpa [U] using ht)
    rw [← part]
    have h := sum_le_sum (s := U) (f := fun _ => p)
      (fun t ht => Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_filter.mp ht).2) (dv t))
    rwa [sum_const,smul_eq_mul] at h
  have eq : (univ.filter fun t => f t = 0).card + U.card = Fintype.card G := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not _
  omega

private theorem missing_lags (pos : 0 < p) (k : ℕ)
    (mass : B.card*S.card + X.card*Y.card ≤ p*k)
    (dv : ∀ t, p ∣ cuts B S t + cuts X Y t) :
    ∃ H : Finset G, H.card = Fintype.card G - k ∧ ∀ z ∈ B, visits S H z = 0 := by
  let f (t : G) := cuts B S t + cuts X Y t
  have total : (∑ t, f t) ≤ p*k := by
    unfold f
    rwa [sum_add_distrib,cuts_sum,cuts_sum]
  have count := zeros p pos f k total dv
  obtain ⟨H,h,sz⟩ := exists_subset_card_eq
    (s := univ.filter fun t => f t = 0) (n := Fintype.card G - k) (by omega)
  refine ⟨H,sz,?_⟩
  intro z hz
  apply card_eq_zero.mpr
  refine eq_empty_of_forall_notMem ?_
  intro u hu
  obtain ⟨m,n⟩ := mem_filter.mp hu
  have e := (mem_filter.mp (h m)).2
  have q : 0 < cuts B S u := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,n⟩⟩
  dsimp only [f] at e
  omega

theorem Census.odd_target (c : Census p S T) (odd : Odd p)
    (b : B.card = p ∨ B.card+1 = p) (bound : X.card*Y.card ≤ p*p)
    (dv : ∀ t, p ∣ cuts B S t + cuts X Y t) : False := by
  have lo := c.lo
  have ord := c.n
  have mass : B.card*S.card + X.card*Y.card ≤ p*(2*B.card+p) := by
    rw [c.a]
    nlinarith only [bound]
  obtain ⟨H,h,z⟩ := missing_lags (by omega) _ mass dv
  exact c.contradiction (H := H) odd b (by omega) z

theorem Census.even_target (c : Census p S T) (odd : Odd p)
    (b : B.card = p) (bound : X.card*Y.card ≤ p*p)
    (dv : ∀ t, p ∣ cuts B Sᶜ t + cuts X Y t) : False := by
  have lo := c.lo
  have ord := c.n
  have mass : B.card*Sᶜ.card + X.card*Y.card ≤ p*(Sᶜ.card+p) := by
    rw [b,mul_add p (Sᶜ.card)]
    exact Nat.add_le_add_left bound _
  obtain ⟨H,h,z⟩ := missing_lags (by omega) _ mass dv
  have := c.a
  rw [card_compl] at h
  exact c.complement (H := H) odd b (by omega) z

end Exit

end ConductorDescent.Interval.Peak
