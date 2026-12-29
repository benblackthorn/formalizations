module

public import RFT31PrimitiveAnti

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {R : Finset (ZMod n)}

/-- Exactly one position from each opposite pair. -/
@[expose] def selectors (R : Finset (ZMod n)) :=
  ∀ j, j + middle n ∈ R ↔ j ∉ R

/-- First seven time indices modulo fourteen. -/
abbrev select14 : Finset (ZMod 14) := Finset.univ.filter (fun j => j.val < 7)
/-- First ten time indices modulo twenty. -/
abbrev select20 : Finset (ZMod 20) := Finset.univ.filter (fun j => j.val < 10)

theorem one14 : selectors select14 := by unfold selectors; decide
theorem one20 : selectors select20 := by unfold selectors; decide

theorem paired_sum (hR : selectors R) (hn : n = n/2*2)
    {M : Type*} [AddCommMonoid M] (f : ZMod n → M) :
    (∑ j, f j) = ∑ j ∈ R, (f j + f (j+middle n)) := by
  unfold selectors at hR
  let F (j : ZMod n) := if j ∈ R then f (j+middle n) else 0
  have he : (∑ j, F j) = ∑ j, F (j+middle n) := by
    symm
    exact Fintype.sum_equiv (Equiv.addRight (middle n)) _ _ (fun _ => rfl)
  have hh : (∑ j ∈ R, f (j+middle n)) = ∑ j, if j ∉ R then f j else 0 := by
    simpa only [F, hR, add_assoc,midpoint_cancel hn,add_zero,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter] using he
  rw [Finset.sum_add_distrib,hh]
  have ht : (∑ j ∈ R, f j) = ∑ j, if j ∈ R then f j else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [ht,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ R <;> simp [h]

theorem paired_count (hR : selectors R) (hn : n = n/2*2)
    (hh : alternatingHalf v) :
    (occupied v).card = 2 * (R.filter fun j => v j ≠ 0).card := by
  unfold alternatingHalf at hh
  have h := paired_sum hR hn (fun j => if v j ≠ 0 then (1 : ℕ) else 0)
  rw [Finset.sum_add_distrib] at h
  simpa only [hh, neg_ne_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    mul_one, occupied, two_mul] using h

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
