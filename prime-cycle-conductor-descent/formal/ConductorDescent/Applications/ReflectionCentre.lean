module

public import ConductorDescent.Applications.DifferenceCounts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# A full fibre between two five-site masks gives a centre of reflection

A full fibre matches each endpoint in one mask with a distinct
endpoint in the other. Swapping these matched partners reflects
the difference set about the given point. On a nonempty proper
subset the centre is unique by summing the positions.
-/

public section

namespace ConductorDescent

variable {S T D : Finset (ZMod 29)} {a b d : ZMod 29}

private theorem endpoint_projections (hs : S.card ≤ 5) (ht : T.card ≤ 5)
    (hd : 5 ≤ differenceCount S T d) :
    (differenceFibre S T d).image Prod.fst = S ∧
    (differenceFibre S T d).image Prod.snd = T := by
  constructor
  · apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun z hz => (mem_differenceFibre.mp hz).1.1
    rw [Finset.card_image_of_injOn]
    · exact hs.trans hd
    · intro x hx y hy he
      have hh := (mem_differenceFibre.mp hx).2.trans (mem_differenceFibre.mp hy).2.symm
      rw [he] at hh
      exact Prod.ext he (sub_right_injective hh)
  · apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun z hz => (mem_differenceFibre.mp hz).1.2
    rw [Finset.card_image_of_injOn]
    · exact ht.trans hd
    · intro x hx y hy he
      have hh := (mem_differenceFibre.mp hx).2.trans (mem_differenceFibre.mp hy).2.symm
      rw [he] at hh
      exact Prod.ext (sub_left_injective hh) he

/-- Closure under reflection of the difference set at a full fibre. -/
theorem reflected_differences (hs : S.card ≤ 5) (ht : T.card ≤ 5)
    (hd : 5 ≤ differenceCount S T d) :
    ∀ x ∈ differenceSet S T, d + d - x ∈ differenceSet S T := by
  intro z hz
  obtain ⟨v, hv, u, hu, rfl⟩ := mem_differenceSet.mp hz
  obtain ⟨he, hf⟩ := endpoint_projections hs ht hd
  rw [← he] at hu
  rw [← hf] at hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨⟨_, hp'⟩, he⟩ := mem_differenceFibre.mp hp
  obtain ⟨⟨hq', _⟩, hf⟩ := mem_differenceFibre.mp hq
  exact mem_differenceSet.mpr ⟨p.2, hp', q.1, hq', by
    rw [show d + d = p.1 - p.2 + (q.1 - q.2) by rw [he, hf]]
    ring⟩

/-- A nonempty proper subset of the prime time axis has at most one
centre of reflection. -/
theorem unique_centre (hn : 0 < D.card) (hl : D.card < 29)
    (ha : ∀ x ∈ D, a + a - x ∈ D) (hb : ∀ x ∈ D, b + b - x ∈ D) :
    a = b := by
  have htwo : (2 : ZMod 29) ≠ 0 := by decide
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hc : (D.card : ZMod 29) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hl.not_ge (Nat.le_of_dvd hn hd)
  have he (c : ZMod 29) (h : ∀ x ∈ D, c + c - x ∈ D) :
      (D.card : ZMod 29) * (c + c) = (∑ x ∈ D, x) + ∑ x ∈ D, x := by
    have hh : (∑ x ∈ D, (c + c - x)) = ∑ x ∈ D, x := by
      refine Finset.sum_bij (fun x _ => c + c - x) h (fun _ _ _ _ he => sub_right_injective he)
        (fun y hy => ⟨_, h y hy, sub_sub_cancel _ _⟩) (fun _ _ => rfl)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hh
    exact sub_eq_iff_eq_add.mp hh
  have ht := mul_left_cancel₀ hc ((he a ha).trans (he b hb).symm)
  rw [← two_mul, ← two_mul] at ht
  exact mul_left_cancel₀ htwo ht

end ConductorDescent
