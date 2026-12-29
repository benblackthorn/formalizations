module

public import Cyc22SquareTenRecurrence
public import Cyc22SquareTenDrift
public import Cyc22EraseFourKernel

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
namespace Residue

/-- Difference of the indicators of the two selected residue sets. -/
@[expose] def signs (M N : Finset Z) : Signs :=
  fun t => (if t ∈ M then 1 else 0) - (if t ∈ N then 1 else 0)

/-- Layer reconstruction with first set complementary and second set unchanged. -/
@[expose] noncomputable def ocean (k : Bool) (M N : Finset Z) := Frame.put k (Mᶜ,N)
/-- Layer reconstruction after a common affine change of the two sets. -/
@[expose] noncomputable def coast (r : Bool) (w : Frame.MapKey) (H Y : Finset Z) :=
  Frame.put r (Frame.move w (H,Y))

/-- Nonzero pair with support and deletion constraints satisfying signed Fourier equations. -/
structure Projected (q : ℂ) (w : Frame.MapKey) (H Y M N : Finset Z)
    (a : Z) (y z : Ray11) : Prop where
  nontrivial : ¬ ((∀ h, y h = 0) ∧ (∀ i, z i = 0))
  absent : ∀ h ∈ H, y h = 0
  outside : ∀ i ∉ Y, z i = 0
  erase : z a = 0
  plus : ∀ t ∈ M, ft q w y t + ft q w z t = 0
  minus : ∀ t ∈ N, ft q w y t - ft q w z t = 0

/-- Existence of a projected pair for every deleted short coordinate. -/
@[expose] def Sample (q : ℂ) (w : Frame.MapKey) (H Y M N : Finset Z) :=
  ∀ a ∈ Y, ∃ y z, Projected q w H Y M N a y z

theorem sample {q : ℂ} (hq : IsPrimitiveRoot q 22) {k r : Bool}
    {w : Frame.MapKey} {H Y M N : Finset Z}
    (h : every q (ocean k M N) (coast r w H Y)) : Sample q w H Y M N := by
  intro a ha
  have op (b : Bool) : (!b) ≠ b := by cases b <;> decide
  have mem : pin r w a ∈ coast r w H Y := by
    erw [pin,coast,physical_image,← Split.in_layer,Frame.read_bit,ite_eq_right (op r)]
    exact ha
  obtain ⟨f,hf,_,gone⟩ := (Shore.mark_iff true _).mp (h (pin r w a) mem)
  let y := Short.rowPart k w f r
  let z := Short.rowPart k w f (!r)
  have eq : Sound.rows r k w y z = f := Short.row_inverse r k w f
  refine ⟨y,z,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨d,e⟩
    apply hf.active
    rw [←eq]
    funext i
    rcases mapped_positions w r i with ⟨i,rfl⟩|⟨i,rfl⟩
    · erw [rows_read,ite_eq_left rfl,d i,mul_zero]; rfl
    · erw [rows_read,ite_eq_right (op r),e i,mul_zero]; rfl
  · intro i hi
    have out : Split.tag r (Frame.aff w i) ∉ coast r w H Y := by
      erw [coast,physical_image,← Split.in_layer,Frame.read_bit,ite_eq_left rfl,
        Finset.mem_compl]
      exact fun bad => bad hi
    change sign r k * f (Split.tag r (Frame.aff w i)) = 0
    rw [hf.off _ out,mul_zero]
  · intro i hi
    have out : Split.tag (!r) (Frame.aff w i) ∉ coast r w H Y := by
      erw [coast,physical_image,← Split.in_layer,Frame.read_bit,ite_eq_right (op r)]
      exact hi
    change sign (!r) k * f (Split.tag (!r) (Frame.aff w i)) = 0
    rw [hf.off _ out,mul_zero]
  · change sign (!r) k * f (pin r w a) = 0
    rw [gone,mul_zero]
  · intro t ht
    have s := hf.ann (Split.tag k t) (by
      erw [ocean,← Split.in_layer,Frame.read_bit,ite_eq_left rfl]
      exact Finset.mem_compl.mpr (fun ht' => Finset.mem_compl.mp ht' ht))
    erw [←eq,Sound.rows_at hq,ite_eq_left rfl] at s
    exact (mul_eq_zero.mp s).resolve_left (Short.val_ne hq _)
  · intro t ht
    have s := hf.ann (Split.tag (!k) t) (by
      erw [ocean,← Split.in_layer,Frame.read_bit,ite_eq_right (op k)]
      exact ht)
    erw [←eq,Sound.rows_at hq,ite_eq_right (op k)] at s
    exact (mul_eq_zero.mp ((mul_eq_zero.mp s).resolve_left (Short.val_ne hq _))).resolve_left
      (sign_ne _ _)

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
