module

public import ConductorDescent.Applications.DifferenceCounts

/-!
# One slot incidence at length 24

When each mask has at most five sites, a difference with positive
multiplicity divisible by five gives a bijection between the masks.
The two sums of sites determine five times the difference. Since
five is invertible modulo 24, only one such difference is possible.
-/

public section

namespace ConductorDescent

variable {S T : Finset (ZMod 24)}

private theorem projection {U : Finset (ZMod 24 × ZMod 24)}
    (f : ZMod 24 × ZMod 24 → ZMod 24) (hs : S.card ≤ 5) (hu : 5 ≤ U.card)
    (hf : ∀ z ∈ U, f z ∈ S) (hi : Set.InjOn f U) :
    U.card = 5 ∧ ∑ z ∈ U, f z = ∑ x ∈ S, x := by
  have hsub : U.image f ⊆ S := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact hf _ hz
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hi] at hc
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_iff.mpr hi]
    omega)
  refine ⟨by omega, ?_⟩
  rw [← he, Finset.sum_image hi]

private theorem one_difference (hs : S.card ≤ 5) (ht : T.card ≤ 5)
    (h : ∀ d, 5 ∣ differenceCount S T d) {x y : ZMod 24} (hx : x ∈ S) (hy : y ∈ T) :
    5 * (x - y) = ∑ a ∈ S, a - ∑ b ∈ T, b := by
  have hp : 0 < differenceCount S T (x - y) :=
    Finset.card_pos.mpr ⟨(x, y), mem_differenceFibre.mpr ⟨⟨hx, hy⟩, rfl⟩⟩
  have hl := Nat.le_of_dvd hp (h _)
  unfold differenceCount at hl
  have h₁ : Set.InjOn Prod.fst
      (differenceFibre S T (x - y) : Set (ZMod 24 × ZMod 24)) := by
    intro a ha b hb he
    have hf := (mem_differenceFibre.mp ha).2.trans (mem_differenceFibre.mp hb).2.symm
    rw [he] at hf
    exact Prod.ext he (sub_right_inj.mp hf)
  have h₂ : Set.InjOn Prod.snd
      (differenceFibre S T (x - y) : Set (ZMod 24 × ZMod 24)) := by
    intro a ha b hb he
    have hf := (mem_differenceFibre.mp ha).2.trans (mem_differenceFibre.mp hb).2.symm
    rw [he] at hf
    exact Prod.ext (sub_left_inj.mp hf) he
  obtain ⟨hc, he⟩ := projection Prod.fst hs hl
    (fun _ hz => (mem_differenceFibre.mp hz).1.1) h₁
  have hf := (projection Prod.snd ht hl (fun _ hz => (mem_differenceFibre.mp hz).1.2) h₂).2
  rw [← he, ← hf, ← Finset.sum_sub_distrib, Finset.sum_congr rfl
    (show ∀ z ∈ differenceFibre S T (x - y), z.1 - z.2 = x - y from
      fun _ hz => (mem_differenceFibre.mp hz).2), Finset.sum_const, hc, nsmul_eq_mul]
  rfl

theorem unique_incidence_impossible (hs : S.card = 4 ∨ S.card = 5)
    (ht : T.card = 4 ∨ T.card = 5) :
    ¬ ∀ d, 5 ∣ differenceCount S T d := by
  intro h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hu := one_difference (by omega) (by omega) h hx hy
  have hv := one_difference (by omega) (by omega) h hx hz
  have hi : Function.Injective ((5 : ZMod 24) * ·) := by
    intro a b he
    have hm := congrArg ((5 : ZMod 24) * ·) he
    rwa [← mul_assoc, ← mul_assoc, show (5 : ZMod 24) * 5 = 1 by decide,
      one_mul, one_mul] at hm
  exact hne (sub_right_inj.mp (hi (hu.trans hv.symm)))

end ConductorDescent
