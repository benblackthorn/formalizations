module

public import ConductorDescent.Interval.SevenSites.Center
import ConductorDescent.Interval.SevenSites.Site
import Mathlib.Data.ZMod.Basic

/-!
# Lifting the finite test back to integers

Each compatible reduction has at most three possible values at a
fixed site once the pivot is fixed. A nonzero residual digit would
instead give all five.
-/

public section

namespace ConductorDescent.Interval.SevenSites

variable {a b : Line.Triple} {t : ℤ}

private theorem narrow : ∀ r u v : Digit, (∀ k : Digit, Near r (u + k * v)) → v = 0 := by
  decide +kernel

private theorem more (h : Restricted a b) (ht : Used a b t) (hn : residue t ≠ 0)
    {d : ℤ} (hd : d ≠ 0) (dv : ∀ x, Used a b x → d ∣ rest t x) :
    ∀ x, Used a b x → d * 5 ∣ rest t x := by
  intro x hx
  have mod : residue (rest t x / d) = 0 := by
    apply narrow (residue t) (residue x)
    intro k
    have ok : Together a b (change t d k) :=
      h _ (change_zero _ _ _)
        (fun i j => change_sub h ht hn hd dv k (.inl ⟨i,rfl⟩) (.inl ⟨j,rfl⟩))
        (fun i j => change_sub h ht hn hd dv k (.inr ⟨i,rfl⟩) (.inr ⟨j,rfl⟩))
    have e := change_pivot d k hn
    have test := near_value ok (change_zero _ _ _) ht (e ▸ hn) hx
    rw [e] at test
    exact test
  have dvd : (5 : ℤ) ∣ rest t x / d :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp mod
  exact (Int.mul_ediv_cancel' (dv _ hx)) ▸ mul_dvd_mul_left d dvd

theorem recover (h : Restricted a b) (ht : Used a b t) (hn : residue t ≠ 0)
    {x : ℤ} (hx : Used a b x) : x = t * center (residue t) (residue x) := by
  have all (m : ℕ) : ∀ y, Used a b y → (5 : ℤ)^m ∣ rest t y := by
    induction m with
    | zero => intros; rw [pow_zero]; exact one_dvd _
    | succ m ih =>
      rw [pow_succ]
      exact more h ht hn (pow_ne_zero _ (by decide)) ih
  apply sub_eq_zero.mp
  apply zero_of_all_powers (by decide : 2 ≤ 5)
  intro m
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact all m x hx

end ConductorDescent.Interval.SevenSites
