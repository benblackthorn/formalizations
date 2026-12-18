module

public import ConductorDescent.Applications.CoverMinimum
public import ConductorDescent.Applications.TableMultiplicity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A restriction on cancellation of two directed products

The rows and columns have sizes four or zero modulo five.
The pooled mass forces at least one full factor in each
table. If one table has two short factors, the opposite
table cannot have even one.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

variable {S T U V : Finset (ZMod 29)}

theorem opposite (hf : SlotTable (differenceCount S T))
    (hu : Length U.card) (hv : Length V.card)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    9 ≤ U.card ∧ 9 ≤ V.card := by
  obtain ⟨X, Y, hx, hy, he⟩ := hf
  have hp : Partner U V := ⟨X, Y, hx, hy, fun d => by rw [he d]; exact h d⟩
  have hr := hp.reflect.lower (by rwa [reflected_size]) (by rwa [reflected_size])
  rw [reflected_size] at hr
  exact ⟨hp.lower hu hv, hr⟩

private theorem residue {n : ℕ} (h : Length n) :
    (n : ZMod 5) = 0 ∨ (n : ZMod 5) = -1 := by
  rcases h.2.2 with hn | hn
  · exact Or.inl ((ZMod.natCast_eq_zero_iff _ _).mpr hn)
  right
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  rw [Nat.cast_add, Nat.cast_one] at he
  exact eq_neg_of_add_eq_zero_left he

theorem small (hs : Length S.card) (ht : Length T.card)
    (hu : Length U.card) (hv : Length V.card)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d)
    (ha : S.card ≤ 5) (hb : T.card ≤ 5) :
    9 ≤ U.card ∧ 9 ≤ V.card := by
  have he := Finset.dvd_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, differenceCount_total (Finset.subset_univ _),
    differenceCount_total (Finset.subset_univ _)] at he
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr he
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hh
  apply opposite _ hu hv h
  unfold Length at hs ht
  apply slot_table (by omega) (by omega)
  by_contra! hn
  rw [show S.card = 4 by omega, show T.card = 4 by omega] at hh
  rcases residue hu with hx | hx <;> rcases residue hv with hy | hy <;>
    rw [hx, hy] at hh <;> exact (by decide : ¬_) hh

end ConductorDescent.ThinProducts
