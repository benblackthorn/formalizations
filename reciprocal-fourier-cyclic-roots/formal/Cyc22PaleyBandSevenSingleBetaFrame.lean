module

public import Cyc22PaleyBandSevenSingleBetaProduct
public import Cyc22PaleyBandSevenSingleConsecutive
public import Cyc22PaleyBandSevenSingleOffsetCut
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Reciprocal

/-- Five tail residues for the reciprocal recurrence. -/
@[expose] def tailKeys : Keys := {2,5,8,9,10}

theorem val_eq (x : F) {n : ℕ} (hn : n < 11) :
    x = (n : F) ↔ x.val = n := by
  constructor
  · rintro rfl
    exact digit_val hn
  · intro he
    apply ZMod.val_injective 11
    exact he.trans (digit_val hn).symm

/-- The complement follows by linear order on the unique representative
below 11. No orbit search or frequency test is involved. -/
theorem tail_eq : fanᶜ = tailKeys := by
  ext x
  simp only [Finset.mem_compl,fan,tailKeys,Finset.mem_insert,Finset.mem_singleton]
  change (¬(x=((0:ℕ):F) ∨ x=((1:ℕ):F) ∨ x=((3:ℕ):F) ∨ x=((4:ℕ):F) ∨
    x=((6:ℕ):F) ∨ x=((7:ℕ):F))) ↔ x=((2:ℕ):F) ∨ x=((5:ℕ):F) ∨ x=((8:ℕ):F) ∨
      x=((9:ℕ):F) ∨ x=((10:ℕ):F)
  rw [val_eq x (n:=0) (by decide),val_eq x (n:=1) (by decide),
    val_eq x (n:=3) (by decide),val_eq x (n:=4) (by decide),
    val_eq x (n:=6) (by decide),val_eq x (n:=7) (by decide),
    val_eq x (n:=2) (by decide),val_eq x (n:=5) (by decide),
    val_eq x (n:=8) (by decide),val_eq x (n:=9) (by decide),
    val_eq x (n:=10) (by decide)]
  have hx := ZMod.val_lt x
  omega

/-- Dilation of the five reciprocal tail residues. -/
@[expose] def orbit (s : F) := tailKeys.image (fun t => s*t)

theorem orbit_mem {s : F} (hs : s ≠ 0) (x : F) :
    x ∈ orbit s ↔ x / s ∈ tailKeys := by
  rw [orbit,Finset.mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rwa [mul_comm s,mul_div_cancel_right₀ _ hs]
  · exact fun h => ⟨_,h,by rw [mul_comm s,div_mul_cancel₀ _ hs]⟩

theorem orbit_iff {s : F} (hs : s ≠ 0) {K : Keys} :
    Kᶜ = fan.image (fun x => s*x) ↔ K = orbit s := by
  have h : (orbit s)ᶜ = fan.image (fun x => s*x) := by
    ext x
    rw [Finset.mem_compl,orbit_mem hs,← tail_eq,Finset.mem_compl,not_not,Finset.mem_image]
    constructor
    · exact fun hv => ⟨_,hv,by rw [mul_comm s,div_mul_cancel₀ _ hs]⟩
    · rintro ⟨y,hy,rfl⟩
      rwa [mul_comm s,mul_div_cancel_right₀ _ hs]
  rw [← h]
  constructor
  · intro he
    simpa only [compl_compl] using congrArg (fun T : Keys => Tᶜ) he
  · exact fun he => congrArg (fun T : Keys => Tᶜ) he

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
