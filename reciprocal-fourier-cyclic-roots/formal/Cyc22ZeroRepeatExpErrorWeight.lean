module

public import Cyc22ZeroRepeatExpErrorFactor

import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open scoped BigOperators

/-- Four error-free slots need only three distinct exceptional bins (0,1,2);
all larger powers may be lowered to the common bucket of weight 3. -/
def weightBucket : Choice → Fin 5 :=
  Sum.elim (fun k => ⟨min k.val 3, by omega⟩) (fun _ => 4)

/-- Degree cost equal to the index except for a cost of nine at the final slot. -/
def bucketCost (i : Fin 5) : ℕ := if i = 4 then 9 else i.val

private theorem bucketCost_le (k : Choice) : bucketCost (weightBucket k) ≤
    extendedWeight k := by
  cases k with
  | inl k =>
    have h : (⟨min k.val 3, by omega⟩ : Fin 5) ≠ 4 := by
      intro he
      have hv := congrArg Fin.val he
      change min k.val 3 = 4 at hv
      omega
    simp [bucketCost, weightBucket, extendedWeight, h]
  | inr _ => exact Nat.le_refl 9

private theorem bucket_collision {a b : Choice} (e : weightBucket a = weightBucket b)
    (h : (weightBucket a).val < 3) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      apply congrArg Sum.inl
      apply Fin.ext
      have hv := congrArg Fin.val e
      change min a.val 3 = min b.val 3 at hv
      change min a.val 3 < 3 at h
      omega
    | inr b =>
      have hv := congrArg Fin.val e
      change min a.val 3 = 4 at hv
      omega
  | inr a =>
    change 4 < 3 at h
    omega

private theorem four_buckets :
    ∀ a b c d : Fin 5,
      (a.val < 3 → a ≠ b) → (a.val < 3 → a ≠ c) → (a.val < 3 → a ≠ d) →
      (b.val < 3 → b ≠ c) → (b.val < 3 → b ≠ d) → (c.val < 3 → c ≠ d) →
      15 ≤ 9 + (bucketCost a + (bucketCost b + (bucketCost c + bucketCost d))) := by
  decide +kernel

/-- Fixed five-slot arithmetic after bucketing; no field coefficients or mask
labels are enumerated. The first slot is an original error slot. -/
private theorem first_error_bucket :
    ∀ f : Fin 5 → Fin 5, f 0 = 4 →
      (∀ i j, (f i).val < 3 → f i = f j → i = j) →
      15 ≤ ∑ j, bucketCost (f j) := by
  intro f hf uniq
  have ne (i j : Fin 5) (h : i ≠ j) (hl : (f i).val < 3) : f i ≠ f j :=
    fun e => h (uniq i j hl e)
  simp only [Fin.sum_univ_succ, hf]
  exact four_buckets (f 1) (f 2) (f 3) (f 4)
    (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide))
    (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide))

/-- Any error-containing injective choice starts at degree fifteen, even when
several of the original error columns are used. -/
theorem extended_error_heavy {k : Fin 5 → Choice} (inj : Function.Injective k)
    (j₀ e : Fin 5) (he : k j₀ = Sum.inr e) :
    15 ≤ ∑ j, extendedWeight (k j) := by
  classical
  let p := Equiv.swap (0 : Fin 5) j₀
  let f : Fin 5 → Fin 5 := fun j => weightBucket (k (p j))
  have h0 : f 0 = 4 := by simp [f, p, he, weightBucket]
  have unique : ∀ i j, (f i).val < 3 → f i = f j → i = j := by
    intro i j hs h
    exact p.injective (inj (bucket_collision h hs))
  calc
    15 ≤ ∑ j, bucketCost (f j) := first_error_bucket f h0 unique
    _ ≤ ∑ j, extendedWeight (k (p j)) := by
      exact Finset.sum_le_sum (fun j _ => bucketCost_le (k (p j)))
    _ = ∑ j, extendedWeight (k j) := Equiv.sum_comp p (fun j => extendedWeight (k j))

end RF.CyclicRootRoles.At22.ZeroRepeat
