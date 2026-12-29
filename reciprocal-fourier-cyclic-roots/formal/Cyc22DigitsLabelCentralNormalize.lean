module

public import Cyc22DigitsLabelCentralCentering

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {u v : F}

/-- First four positive moments have the same prescribed value. -/
abbrev Four (D : Keys) (t : F → F) (m : F) : Prop :=
  ∀ j ≤ 3, (∑ x ∈ D, (t x)^(j+1)) = m

theorem full_four (p : Pencil C D 8 3) (hf : C ∪ D = Finset.univ) (hc : D.card = 5) :
    ∃ h, Four D (fun x => x-h) 0 := by
  obtain ⟨h,hh⟩ := full_drift p hf hc
  refine ⟨h,fun j hj => ?_⟩
  simpa only [one_mul] using centered (f := fun _ => 1) hh hj

/-- Normalize the true double to zero and the true hole to one.
The four singleton sites and the double stay in the same sum. -/
@[expose] def localKey (u v x : F) : F := (x-u)/(v-u)

theorem local_adjacent (p : Pencil C D 8 3) (hh : (C ∪ D)ᶜ = {v}) (hu : u ∈ C ∩ D)
    (hne : v ≠ u) (j : ℕ) (hj : j ≤ 2) :
    (∑ x ∈ D, (localKey u v x)^(j+1+1)) = ∑ x ∈ D, (localKey u v x)^(j+1) := by
  have h := centered (hole_drift p hh hu) hj
  have hm : v-u ≠ 0 := sub_ne_zero.mpr hne
  have ht (x : F) : (v-u)^(j+1) * localKey u v x ^ (j+1) = (x-u)^(j+1) := by
    rw [← mul_pow,localKey,mul_comm,div_mul_cancel₀ _ hm]
  apply mul_left_cancel₀ (pow_ne_zero (j+1+1) hm)
  rw [← sub_eq_zero,← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro x _
  have ht' : (v-u) * localKey u v x = x-u := by
    rw [localKey,mul_comm,div_mul_cancel₀ _ hm]
  calc
    _ = ((v-u) * localKey u v x - (v-u)) *
        ((v-u)^(j+1) * localKey u v x ^ (j+1)) := by
      rw [pow_succ _ (j+1), pow_succ (localKey u v x) (j+1)]
      ring
    _ = _ := by rw [ht',ht]; ring

theorem hole_four (p : Pencil C D 8 3) (hh : (C ∪ D)ᶜ = {v}) (hu : u ∈ C ∩ D)
    (hne : v ≠ u) : ∃ m, Four D (localKey u v) m := by
  refine ⟨∑ x ∈ D, localKey u v x ^ (0+1 : ℕ),?_⟩
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (local_adjacent p hh hu hne j (by omega)).trans (ih (by omega))

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
