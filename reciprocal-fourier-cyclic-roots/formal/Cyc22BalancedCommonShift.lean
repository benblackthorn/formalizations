module

public import Cyc22BalancedPrefix

/-!
# The common long value follows by integer cancellation, not by reduction
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem slide {R : Type*} [AddCommMonoid R] (f : F → R) (a : F) :
    ∑ i : F, f (i+a) = ∑ i : F, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

theorem total (w : F → ℤ) (g : Tab) (d : F) :
    ∑ i : F, takeAt w g d i = ∑ x : F, w x * ∑ i : F, g x i := by
  unfold takeAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  simp only [sub_eq_add_neg, slide (g x)]

private theorem flat (v : F → ℤ) (h : ∀ i, v (i+1) - v i = 0) (i : F) :
    v i = v 0 := by
  have t (n : ℕ) : v (n : F) = v 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, sub_eq_zero.mp (h _), ih]
  simpa only [ZMod.natCast_zmod_val] using t i.val

private theorem flat_zero (v : F → ℤ) (h : ∀ i, v (i+1) - v i = 0)
    (s : ∑ i : F, v i = 0) (i : F) : v i = 0 := by
  have hh : ∑ i : F, v i = 11 * v 0 := by
    calc
      _ = ∑ _ : F, v 0 := Finset.sum_congr rfl fun j _ => flat v h j
      _ = 11 * v 0 := by simp [ZMod.card]
  rw [flat v h i]
  exact (mul_eq_zero.mp (hh.symm.trans s)).resolve_left (by decide)

/-- An integer identity for the whole translated sums. This does not cancel
11 in the residue field. -/
theorem Step.same {f g : Tab} (v : Step f g) (w : F → ℤ) (d e : F)
    (he : ∀ i, takeAt w f d i = takeAt w f e i) (i : F) :
    takeAt w g d i = takeAt w g e i := by
  let b := fun j => takeAt w g d j - takeAt w g e j
  have hb (j : F) : b (j+1) - b j = 0 := by
    unfold b
    rw [sub_sub_sub_comm, v.price, v.price, he, sub_self]
  have hs : ∑ j : F, b j = 0 := by
    unfold b
    rw [Finset.sum_sub_distrib,total,total,sub_self]
  exact sub_eq_zero.mp (flat_zero b hb hs i)

theorem Seed.common {c : Cut} {f g : Tab} (h : Seed c f) (v : Step f g) :
    ∃ b : ℤ, ∀ d ∈ c.L, ∀ i, takeAt 1 g d i = b := by
  by_cases hl : c.L.Nonempty
  · obtain ⟨e,he⟩ := hl
    refine ⟨takeAt 1 g e 0, ?_⟩
    intro d hd i
    have hb (j : F) : takeAt 1 g e (j+1) - takeAt 1 g e j = 0 := by
      rw [v.price, h.long e he j]
    have eq (j : F) : takeAt 1 f d j = takeAt 1 f e j := by
      rw [h.long d hd, h.long e he]
    exact (v.same 1 d e eq i).trans (flat (takeAt 1 g e) hb i)
  · exact ⟨0, fun d hd => (hl ⟨d,hd⟩).elim⟩

theorem Seed.short_up {c : Cut} {f g : Tab} (h : Seed c f)
    (v : Step f g) : ShortEq c g :=
  fun d hd e he => v.same c.sign d e (h.short d hd e he)

theorem Seed.next {c : Cut} {f g : Tab} (h : Seed c f)
    (v : Step f g) (hs : Supported c g) (hm : ∀ x, ∑ i, g x i = 0) :
    Seed c g := by
  refine ⟨hs, hm, ?_, h.short_up v⟩
  intro d hd i
  refine flat_zero (takeAt 1 g d) ?_ ?_ i
  · intro j
    rw [v.price, h.long d hd]
  · rw [total]
    simp only [hm, mul_zero, Finset.sum_const_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
